import Circuits

/// The world a model of the solver describes, in the words and layout of the Z3 version's log.
extension Model {
  static let standingNames = ["active", "contested", "feigned", "former", "defected"]
  static let sourceNames = ["writer", "paratext", "text", "inferred"]
  static let routeNames = [-1: "-", 0: "birth", 1: "upbringing", 2: "oath", 3: "place", 4: "label"]
  static let outcomeNames = [0: "negated", 1: "value", 2: "conflict", 3: "not-inheritable", 4: "unknown"]
  static let stepNames = [
    0: "override", 1: "membership", 2: "descent", 3: "birthplace", 4: "residence", 5: "world default", 6: "none",
  ]
  static let factionScales = ["alliance", "organisation", "division", "unit"]
  static let placeScales = ["realm", "region", "settlement", "district", "street", "site", "room"]
  static let eventScales = ["period", "event", "scene"]
  static let presences = ["physical", "mobile", "virtual"]
  static let keyKinds = ["value (member, inward)", "expression (member, outward)", "disagreement (group)"]

  func dump(_ p: Problem, _ r: Resolver?, extra: [String] = []) -> String {
    let iv = { (t: IntTerm) in p.value(t) }
    let bv = { (b: Bit) in p.value(b) }
    var lines: [String] = []
    let add = { (s: String) in lines.append("    " + s) }
    let gn = { (g: Int) in g < 0 ? "-" : "G\(g + 1)" }
    let cn = { (c: Int) in c < 0 ? "-" : "C\(c + 1)" }
    let pn = { (x: Int) in x < 0 ? "-" : "P\(x + 1)" }
    let en = { (e: Int) in e < 0 ? "end of story" : "E\(e + 1)" }
    let kn = { (k: Int) in "K\(k + 1)" }
    let an = { (a: Int) in a < 0 ? "-" : "A\(a + 1)" }
    let tgtName = { (t: Int) in t < self.nG ? gn(t) : "CD\(t - self.nG + 1)" }
    let pick = { (names: [String], i: Int) in i >= 0 && i < names.count ? names[i] : "?" }
    if let r {
      add("question: \(cn(iv(q.c))), \(kn(iv(q.k))), at \(en(iv(q.t))), audience \(gn(iv(q.a)))")
      var outs = "answer: \(Model.outcomeNames[iv(r.out)] ?? "?") by \(Model.stepNames[iv(r.step)] ?? "?")"
      let gs = (0..<nG).filter { bv(r.ans[$0]) }.map(gn)
      if !gs.isEmpty { outs += ", from \(gs.joined(separator: ", "))" }
      add(outs)
    }
    for k in 0..<n where bv(kex[k]) {
      add(
        "\(kn(k)): \(pick(Model.keyKinds, iv(kkind[k])))"
          + (bv(wdecl[k]) ? "; world default S\(iv(wval[k]) + 1)" : ""))
    }
    for g in 0..<nG where bv(gex[g]) {
      var bits = ["\(gn(g)) \(g < n ? "culture" : "faction")"]
      if iv(gp[g]) >= 0 { bits.append("parent \(gn(iv(gp[g])))") }
      if g >= n {
        bits.append(pick(Model.factionScales, iv(us[g])))
        if bv(aff[g]) {
          bits.append("affiliated")
        } else if iv(gp[g]) >= 0 {
          bits.append("structural")
        }
        if bv(isfam[g]) { bits.append("family") }
      }
      let routes = zip(["birth", "upbringing", "oath", "place"], adm[g]).filter { bv($0.1) }.map(\.0)
      bits.append("routes " + routes.joined(separator: "/"))
      let hp = (0..<n).filter { bv(home[g][$0]) }.map(pn)
      if !hp.isEmpty { bits.append("home " + hp.joined(separator: ",")) }
      let ds = (0..<n).filter { bv(decl[g][$0]) }.map {
        "\(kn($0))=S\(iv(val[g][$0]) + 1)(\(pick(Model.sourceNames, iv(dsrc[g][$0]))))"
      }
      if !ds.isEmpty { bits.append("declares " + ds.joined(separator: " ")) }
      let ex = (0..<n).filter { bv(excl[g][$0]) }.map(kn)
      if !ex.isEmpty { bits.append("excludes " + ex.joined(separator: ",")) }
      if iv(esrc[g]) != 0 { bits.append("entry source \(pick(Model.sourceNames, iv(esrc[g])))") }
      if iv(fromCand[g]) >= 0 { bits.append("adopted from CD\(iv(fromCand[g]) + 1)") }
      add(bits.joined(separator: "; "))
    }
    for c in 0..<n where bv(cex[c]) {
      var bits = ["\(cn(c)) character"]
      if iv(born[c]) >= 0 { bits.append("born in \(pn(iv(born[c])))") }
      for k in 0..<n {
        let o = iv(ovr[c][k])
        if o != 0 { bits.append("override \(kn(k)) " + (o == 2 ? "negate" : "replace S\(iv(ovrval[c][k]) + 1)")) }
      }
      add(bits.joined(separator: "; "))
    }
    for x in 0..<n where bv(pex[x]) {
      let homes = (0..<nG).filter { bv(home[$0][x]) }
      add(
        "\(pn(x)) place; \(pick(Model.placeScales, iv(pl[x]))); \(pick(Model.presences, iv(ppres[x])))"
          + (iv(pp[x]) >= 0 ? "; parent \(pn(iv(pp[x])))" : "")
          + (homes.isEmpty ? "" : "; home of " + homes.map(gn).joined(separator: ",")))
    }
    for t in 0..<n where bv(tex[t]) { add("T\(t + 1) timeline") }
    for e in 0..<n where bv(eex[e]) {
      add(
        "\(en(e)) on T\(iv(etl[e]) + 1); \(pick(Model.eventScales, iv(esc[e]))); chronology \(iv(ech[e]))"
          + (iv(epe[e]) >= 0 ? "; parent \(en(iv(epe[e])))" : ""))
    }
    for a in 0..<n where bv(aex[a]) {
      let deps = (0..<n).filter { bv(dep[a][$0]) }.map(an).joined(separator: ",")
      let runText =
        bv(aderiv[a]) ? "" : bv(hasRun[a]) ? "; run \(iv(fires[a])) fires of \(iv(cases[a])) cases" : "; no run"
      add(
        "\(an(a)) \(bv(aderiv[a]) ? "derivation" : "signal"); usable \(bv(full.usable[a]) ? "True" : "False"); "
          + "depends on \(deps.isEmpty ? "-" : deps)\(runText)")
    }
    for c in 0..<n {
      if bv(clex[c]) {
        add(
          "CL\(c + 1) claim on \(gn(iv(clsubj[c]))) \(kn(iv(clkey[c])))=S\(iv(clval[c]) + 1); "
            + "\(pick(Model.sourceNames, iv(clsrc[c]))) via \(an(iv(clan[c])))" + (bv(clrev[c]) ? "; revoked" : ""))
      }
      if bv(cdex[c]) {
        add(
          "CD\(c + 1) candidate type \(pick(["culture", "faction", "group"], iv(cdtype[c]))); "
            + "referent \(iv(cdref[c]) + 1); \(pick(Model.sourceNames, iv(cdsrc[c]))) via \(an(iv(cdan[c])))")
      }
    }
    for kind in LinkKind.allCases {
      let lv = L(kind)
      for i in 0..<n where bv(lv.ex[i]) {
        let f = iv(lv.frm[i])
        let t = iv(lv.tgt[i])
        let fromName = kind == .splinter ? gn(f) : cn(f)
        let toName: String
        switch kind {
        case .member, .denies: toName = tgtName(t)
        case .resides: toName = pn(t)
        case .takes: toName = en(t)
        case .parent: toName = cn(t)
        case .splinter: toName = gn(t)
        }
        var bits = [
          "\(kind.shortName)\(i + 1) \(kind.rawValue): \(fromName) -> \(toName)",
          iv(lv.mk[i]) == Code.engine ? "engine" : "writer",
        ]
        if kind != .parent && kind != .splinter {
          bits.append(
            "source \(pick(Model.sourceNames, iv(lv.src[i])))" + (iv(lv.an[i]) >= 0 ? " via \(an(iv(lv.an[i])))" : ""))
          if bv(lv.rev[i]) { bits.append("revoked") }
          if iv(lv.adopts[i]) >= 0 { bits.append("adopts \(kind.shortName)\(iv(lv.adopts[i]) + 1)") }
        }
        if kind == .member {
          bits += [
            Model.routeNames[iv(lv.route[i])] ?? "?", pick(Model.standingNames, iv(lv.standing[i])),
            pick(["owned", "projected"], iv(lv.hold[i])), pick(["core", "ordinary", "marginal"], iv(lv.strength[i])),
          ]
        }
        if kind == .splinter {
          let listed = (0..<n).filter { bv(lv.sk[i][$0]) }.map(kn).joined(separator: ",")
          bits.append("lists " + (listed.isEmpty ? "nothing" : listed))
        }
        if iv(lv.since[i]) >= 0 { bits.append("since \(en(iv(lv.since[i])))") }
        if iv(lv.until[i]) >= 0 { bits.append("until \(en(iv(lv.until[i])))") }
        add(bits.joined(separator: "; "))
      }
    }
    for x in extra { add(x) }
    return lines.joined(separator: "\n")
  }
}
