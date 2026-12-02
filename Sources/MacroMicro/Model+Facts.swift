import Circuits

extension Model {
  func makeFacts() {
    let full = full
    let isC = { (g: Int) in g < self.n }
    for k in 0..<n {
      F(
        "P6_kind_fixes_scope_face", "P6",
        implies(
          kex[k],
          and([
            eq(kscope[k], ite(eq(kkind[k], Code.kindDisagreement), 1, 0)),
            eq(kface[k], ite(eq(kkind[k], Code.kindValue), 0, ite(eq(kkind[k], Code.kindExpression), 1, 2))),
          ])))
      for k2 in (k + 1)..<max(k + 1, n) {
        F("P2_unique_key_names", "P2", implies(and([kex[k], kex[k2]]), ne(kname[k], kname[k2])))
      }
      F("P2_world_declares_existing_key", "P2", implies(wdecl[k], kex[k]))
    }
    for g in 0..<nG { F("P19_entries_by_writer", "P19", implies(gex[g], eq(gmk[g], Code.writer))) }
    for c in 0..<n {
      F("P19_entries_by_writer", "P19", implies(cex[c], eq(cmk[c], Code.writer)))
      F("P19_entries_by_writer", "P19", implies(pex[c], eq(pmk[c], Code.writer)))
      F("P19_entries_by_writer", "P19", implies(eex[c], eq(emk[c], Code.writer)))
      F("P19_entries_by_writer", "P19", implies(tex[c], eq(tmk[c], Code.writer)))
      F("P19_entries_by_writer", "P19", implies(lex[c], eq(lmk[c], Code.writer)))
      F("P19_findings_by_engine", "P19", implies(aex[c], eq(amk[c], Code.engine)))
      F("P19_findings_by_engine", "P19", implies(clex[c], eq(clmk[c], Code.engine)))
      F("P19_findings_by_engine", "P19", implies(cdex[c], eq(cdmk[c], Code.engine)))
    }
    for g in 0..<nG {
      let gpg = gp[g]
      F(
        "P8_parent_is_same_kind", "P3,P8",
        implies(
          and([gex[g], ge(gpg, 0)]),
          and([sel(gpg, gex, false), sel(gpg, (0..<nG).map { bit(isC($0) == isC(g)) }, false)])))
      F("P8_no_parent_when_absent", "P8", implies(not(gex[g]), eq(gpg, -1)))
      if !isC(g) {
        F("P8_faction_strictly_larger", "P8", implies(and([gex[g], ge(gpg, 0)]), lt(sel(gpg, us, 9), us[g])))
      } else {
        F("P8_culture_no_circle", "P8", implies(and([gex[g], ge(gpg, 0)]), lt(sel(gpg, crank, 9), crank[g])))
      }
      F("P9_affiliate_needs_faction_parent", "P9", implies(aff[g], and([bit(!isC(g)), ge(gpg, 0)])))
      F(
        "P7_culture_routes", "P7",
        implies(and([gex[g], bit(isC(g))]), or([adm[g][Code.routeBirth], adm[g][Code.routeUpbringing]])))
      if !isC(g) {
        F("P7_faction_routes", "P7", implies(and([gex[g], not(isfam[g])]), or([adm[g][2], adm[g][3]])))
      } else {
        F("P7_family_only_faction", "P7", not(isfam[g]))
      }
      F("P7_entered_by_is_stated", "P7", implies(gex[g], or(adm[g])))
      F("P7_home_only_places", "P7", implies(not(gex[g]), and(home[g].map { not($0) })))
      let fc = fromCand[g]
      F(
        "P17_entry_source", "P17",
        implies(
          gex[g], or([eq(esrc[g], Code.sourceWriter), eq(esrc[g], Code.sourceParatext), eq(esrc[g], Code.sourceText)])))
      F(
        "P17_entry_writer_has_no_analytic", "P17",
        implies(eq(esrc[g], Code.sourceWriter), and([eq(ean[g], -1), eq(fc, -1)])))
      F(
        "P20_entry_text_names_candidate", "P20",
        implies(and([gex[g], eq(esrc[g], Code.sourceText)]), and([ge(fc, 0), ge(ean[g], 0)])))
      let typeOK = (0..<n).map { d in
        isC(g)
          ? or([eq(cdtype[d], 0), eq(cdtype[d], 2)]) : or([eq(cdtype[d], 1), eq(cdtype[d], 2)])
      }
      F(
        "P20_adopt_candidate", "P20",
        implies(
          ge(fc, 0),
          and([
            gex[g], sel(fc, cdex, false), eq(sel(fc, cdsrc, -1), esrc[g]), eq(sel(fc, cdan, -2), ean[g]),
            sel(fc, typeOK, false),
          ])))
      F(
        "P17_entry_analytic_ok", "P17",
        implies(
          ge(ean[g], 0),
          and([
            sel(ean[g], aex, false), sel(ean[g], (0..<n).map { prod[$0][Code.makesName] }, false),
            not(sel(ean[g], aderiv, true)),
          ])))
      for g2 in (g + 1)..<max(g + 1, nG) {
        F("P20_candidate_adopted_once", "P20", implies(ge(fc, 0), ne(fromCand[g2], fc)))
      }
    }
    for g in 0..<nG {
      for k in 0..<n {
        let d = decl[g][k]
        let e = excl[g][k]
        F("P6_trait_on_existing", "P6", implies(or([d, e]), and([gex[g], kex[k]])))
        F(
          "P8_exclusion_only_of_given_key", "P6,P9",
          implies(e, and([not(d), ge(gp[g], 0), not(aff[g]), m2(full.gives, gp[g], k)])))
        F(
          "P20_no_stray_source", "P17",
          implies(not(d), and([eq(dsrc[g][k], 0), eq(dan[g][k], -1), eq(dclaim[g][k], -1), not(own[g][k])])))
        let ds = dsrc[g][k]
        let da = dan[g][k]
        let dc = dclaim[g][k]
        F(
          "P17_value_writer_no_analytic", "P17",
          implies(and([d, eq(ds, Code.sourceWriter)]), and([eq(da, -1), eq(dc, -1)])))
        F(
          "P17_value_text_names_analytic_and_claim", "P17",
          implies(and([d, eq(ds, Code.sourceText)]), and([ge(da, 0), ge(dc, 0)])))
        F("P17_value_inferred_names_analytic", "P17", implies(and([d, eq(ds, Code.sourceInferred)]), ge(da, 0)))
        F(
          "P17_value_analytic_ok", "P17",
          implies(
            ge(da, 0),
            and([
              sel(da, aex, false), sel(da, (0..<n).map { prod[$0][Code.makesTrait] }, false),
              ite(eq(ds, Code.sourceInferred), sel(da, aderiv, false), not(sel(da, aderiv, true))),
            ])))
        F(
          "P20_adopt_claim", "P20",
          implies(
            ge(dc, 0),
            and([
              d, sel(dc, clex, false), eq(sel(dc, clsubj, -1), g), eq(sel(dc, clkey, -1), k),
              eq(sel(dc, clsrc, -1), ds), eq(sel(dc, clan, -2), da), or([eq(sel(dc, clval, -1), val[g][k]), own[g][k]]),
            ])))
        for g2 in 0..<nG {
          for k2 in 0..<n where (g2, k2) > (g, k) {
            F("P20_claim_adopted_once", "P20", implies(ge(dc, 0), ne(dclaim[g2][k2], dc)))
          }
        }
      }
    }
    for c in 0..<n {
      F(
        "P17_claim_analytic", "P17",
        implies(
          clex[c],
          and([
            sel(clan[c], aex, false), sel(clan[c], (0..<n).map { prod[$0][Code.makesTrait] }, false),
            ite(eq(clsrc[c], Code.sourceInferred), sel(clan[c], aderiv, false), not(sel(clan[c], aderiv, true))),
            sel(clkey[c], kex, false), sel(clsubj[c], gex, false),
          ])))
      F(
        "P17_candidate_analytic", "P17",
        implies(
          cdex[c],
          and([
            sel(cdan[c], aex, false), sel(cdan[c], (0..<n).map { prod[$0][Code.makesName] }, false),
            not(sel(cdan[c], aderiv, true)),
          ])))
    }
    for c in 0..<n {
      F("P3_character_ends", "P3", implies(cex[c], or([eq(born[c], -1), sel(born[c], pex, false)])))
      F("P3_character_ends", "P3", implies(not(cex[c]), eq(born[c], -1)))
      for k in 0..<n { F("P3_override_ends", "P3", implies(gt(ovr[c][k], 0), and([cex[c], kex[k]]))) }
      let p = pp[c]
      F(
        "P8_place_parent", "P8",
        implies(pex[c], or([eq(p, -1), and([sel(p, pex, false), lt(sel(p, pl, 9), pl[c])])])))
      F("P8_place_no_parent_when_absent", "P8", implies(not(pex[c]), eq(p, -1)))
      F("P10_mobile_has_no_parent", "P10", implies(and([pex[c], eq(ppres[c], 1)]), eq(p, -1)))
      F(
        "P10_virtual_only_in_virtual", "P10",
        implies(and([pex[c], eq(ppres[c], 2)]), or([eq(p, -1), eq(sel(p, ppres, 0), 2)])))
      F(
        "P10_physical_never_in_virtual", "P10",
        implies(and([pex[c], ne(ppres[c], 2)]), or([eq(p, -1), ne(sel(p, ppres, 0), 2)])))
    }
    for e in 0..<n {
      F("P8_event_timeline", "P8", implies(eex[e], sel(etl[e], tex, false)))
      F("P8_period_has_no_parent", "P8", implies(and([eex[e], eq(esc[e], 0)]), eq(epe[e], -1)))
      F(
        "P8_event_one_scale_up_same_timeline", "P8",
        implies(
          and([eex[e], gt(esc[e], 0)]),
          and([
            ge(epe[e], 0), sel(epe[e], eex, false), eq(sel(epe[e], esc, 9), esc[e].shifted(by: -1)),
            eq(sel(epe[e], etl, -1), etl[e]),
          ])))
      F("P8_event_no_parent_when_absent", "P8", implies(not(eex[e]), eq(epe[e], -1)))
      for f in (e + 1)..<max(e + 1, n) {
        F(
          "P26_chronology_once_among_siblings", "P26",
          implies(
            and([eex[e], eex[f], eq(etl[e], etl[f]), eq(esc[e], esc[f]), eq(epe[e], epe[f])]), ne(ech[e], ech[f])))
      }
    }
    for l in 0..<n {
      let x = lext[l]
      F(
        "P8_lexicon_extends", "P8",
        implies(
          and([lex[l], ge(x, 0)]),
          and([
            sel(x, lex, false), lt(sel(x, lrank, 9), lrank[l]),
            sel(x, (0..<n).map { full.ownerAbove(lown[$0], lown[l]) }, false),
          ])))
      F("P8_lexicon_no_extends_when_absent", "P8", implies(not(lex[l]), eq(x, -1)))
      F("P3_lexicon_owner_exists", "P3", implies(lex[l], full.ownerExists(lown[l])))
    }
    for a in 0..<n {
      F(
        "P18_derivation_has_no_controls", "P18",
        implies(and([aex[a], aderiv[a]]), and([not(hasRun[a]), not(hasLift[a])])))
      F(
        "P23_gate_parameters", "P23",
        and([le(fires[a], cases[a]), le(allowed[a], cases[a]), implies(hasLift[a], hasRun[a])]))
      F(
        "P18_analytic_absent_is_bare", "P18",
        implies(
          not(aex[a]), and([and(dep[a].map { not($0) }), and(prod[a].map { not($0) }), not(hasRun[a])])))
      for b in 0..<n {
        F("P8_dependencies_are_acyclic", "P8", implies(dep[a][b], and([aex[a], aex[b], lt(arank[b], arank[a])])))
      }
    }
    makeLinkFacts(full)
    for g in 0..<nG {
      F(
        "ADDED_walk_terminates", "(not in the principles)",
        implies(and([gex[g], ge(gp[g], 0)]), lt(sel(gp[g], wrank, 99), wrank[g])))
    }
  }

  func makeLinkFacts(_ full: View) {
    for kind in LinkKind.allCases {
      let lv = L(kind)
      for i in 0..<n {
        let ex = lv.ex[i]
        let frm = lv.frm[i]
        let tgt = lv.tgt[i]
        let mk = lv.mk[i]
        let an = lv.an[i]
        let src = lv.src[i]
        let ad = lv.adopts[i]
        let sn = lv.since[i]
        let un = lv.until[i]
        switch kind {
        case .splinter:
          F("P3_typed_ends", "P3", implies(ex, and([sel(frm, gex, false), sel(tgt, gex, false), ne(frm, tgt)])))
        case .member, .denies:
          F(
            "P3_typed_ends", "P3",
            implies(
              ex,
              and([
                sel(frm, cex, false),
                or([
                  and([lt(tgt, nG), sel(tgt, gex, false)]),
                  and([ge(tgt, nG), eq(mk, Code.engine), sel(tgt.shifted(by: -nG), cdex, false)]),
                ]),
              ])))
        case .resides, .takes, .parent:
          let tx = kind == .resides ? pex : kind == .takes ? eex : cex
          F("P3_typed_ends", "P3", implies(ex, and([sel(frm, cex, false), sel(tgt, tx, false)])))
          if kind == .takes {
            F("P3_takes_part_in_event_or_scene", "P3", implies(ex, gt(sel(tgt, esc, 0), 0)))
          }
          if kind == .parent {
            F(
              "P8_parentage_no_circle", "P8",
              implies(ex, and([ne(frm, tgt), lt(sel(frm, prank, 9), sel(tgt, prank, -1))])))
          }
        }
        if kind == .parent || kind == .splinter {
          F(
            "P19_writer_only_kinds", "P19",
            implies(
              ex,
              and([
                eq(mk, Code.writer), or([eq(src, Code.sourceWriter), eq(src, Code.sourceParatext)]), eq(ad, -1),
              ])))
          F("P17_writer_only_no_analytic", "P17", implies(ex, and([eq(an, -1)])))
        } else if let pidx = kind.product {
          F(
            "P19_engine_link_never_writer", "P17,P19",
            implies(
              and([ex, eq(mk, Code.engine)]),
              and([
                ne(src, Code.sourceWriter), ge(an, 0), eq(ad, -1), sel(an, aex, false),
                sel(an, (0..<n).map { prod[$0][pidx] }, false),
                ite(eq(src, Code.sourceInferred), sel(an, aderiv, false), not(sel(an, aderiv, true))),
              ])))
          F(
            "P19_writer_link_source", "P17,P19",
            implies(and([ex, eq(mk, Code.writer)]), ne(src, Code.sourceInferred)))
          F(
            "P17_writer_source_no_analytic", "P17",
            implies(and([ex, eq(mk, Code.writer), eq(src, Code.sourceWriter)]), and([eq(an, -1), eq(ad, -1)])))
          F(
            "P20_text_link_names_engine_link", "P20",
            implies(and([ex, eq(mk, Code.writer), eq(src, Code.sourceText)]), and([ge(ad, 0), ge(an, 0)])))
          let sameTarget =
            kind == .member || kind == .denies
            ? eq(sel(ad, full.tgv[kind] ?? [], -9), (full.tgv[kind] ?? [])[i]) : eq(sel(ad, lv.tgt, -1), tgt)
          F(
            "P20_adopt_link", "P20",
            implies(
              ge(ad, 0),
              and([
                ex, eq(mk, Code.writer), eq(src, Code.sourceText), ne(ad, i), sel(ad, lv.ex, false),
                eq(sel(ad, lv.mk, -1), Code.engine), eq(sel(ad, lv.frm, -1), frm), eq(sel(ad, lv.an, -2), an),
                sameTarget,
              ])))
          for j in (i + 1)..<max(i + 1, n) {
            F("P20_link_adopted_once", "P20", implies(ge(ad, 0), ne(lv.adopts[j], ad)))
          }
        }
        if kind == .member || kind == .denies || kind == .resides {
          F(
            "P26_since_until_are_events", "P26",
            and([
              implies(ge(sn, 0), and([ex, sel(sn, eex, false)])), implies(ge(un, 0), and([ex, sel(un, eex, false)])),
            ]))
          F(
            "P26_since_before_until_one_timeline", "P26",
            implies(and([ge(sn, 0), ge(un, 0)]), and([eq(sel(sn, etl, -1), sel(un, etl, -2)), lt3(posv(sn), posv(un))])))
        } else {
          F("P26_no_time_on_kind", "P26", and([eq(sn, -1), eq(un, -1)]))
        }
        if kind == .member {
          let st = lv.standing[i]
          let hd = lv.hold[i]
          let rt = lv.route[i]
          F(
            "P11_former_defected_say_when_ended", "P11",
            implies(and([ex, or([eq(st, Code.former), eq(st, Code.defected)])]), ge(un, 0)))
          F("P11_label_only_projected", "P11", implies(and([ex, eq(rt, Code.routeLabel)]), eq(hd, Code.projected)))
          F(
            "P11_route_admitted", "P11",
            implies(and([ex, ge(rt, 0), le(rt, 3), lt(tgt, nG)]), m2(adm, tgt, rt)))
          F("P11_route_none_or_known", "P11", implies(not(ex), eq(rt, -1)))
        }
      }
      if kind == .splinter {
        for i in 0..<n {
          let ex = lv.ex[i]
          let frm = lv.frm[i]
          let tgt = lv.tgt[i]
          for j in (i + 1)..<max(i + 1, n) {
            F("P9_one_splinter_source_per_group", "P9", implies(and([ex, lv.ex[j]]), ne(lv.frm[j], frm)))
          }
          F("P9_splinter_not_a_part_of_what_it_left", "P9", implies(ex, not(m2(full.prc, frm, tgt))))
          for k in 0..<n {
            F(
              "P9_splinter_lists_only_keys_the_source_has", "P9",
              implies(and([ex, lv.sk[i][k]]), m2(full.gives, tgt, k)))
            F("P9_splinter_no_stray_keys", "P9", implies(not(ex), not(lv.sk[i][k])))
          }
          F(
            "ADDED_walk_terminates", "(not in the principles)",
            implies(ex, and([gt(sel(frm, wrank, 0), sel(tgt, wrank, 99))])))
        }
      }
    }
  }
}
