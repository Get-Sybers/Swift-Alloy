import Circuits

/// The variables of the links of one kind, indexed by link.
struct LinkVariables {
  var ex: [Bit] = []
  var frm: [IntTerm] = []
  var tgt: [IntTerm] = []
  var mk: [IntTerm] = []
  var an: [IntTerm] = []
  var src: [IntTerm] = []
  var rev: [Bit] = []
  var adopts: [IntTerm] = []
  var since: [IntTerm] = []
  var until: [IntTerm] = []
  var route: [IntTerm] = []
  var standing: [IntTerm] = []
  var hold: [IntTerm] = []
  var strength: [IntTerm] = []
  /// For a splinter: the keys it lists.
  var sk: [[Bit]] = []
}
