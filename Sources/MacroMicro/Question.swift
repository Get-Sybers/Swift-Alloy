import Circuits

/// The free question the resolver answers: a character, a key, a point in story time (-1 for the end of the story) and
/// an audience (-1 for none).
struct Question {
  let c: IntTerm
  let k: IntTerm
  let t: IntTerm
  let a: IntTerm
}
