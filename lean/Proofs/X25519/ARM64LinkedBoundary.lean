import Proofs.X25519.ARM64LinkedRounds
import Proofs.X25519.ARM64ReturnNative
import Proofs.X25519.ARM64OutcomeTrace

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)

theorem EntryReplay.linked {base : BitVec 64} {s : Arm64.State}
    (run : EntryReplay base s) : ∃ events, LinkedReplay base s events (pointEntry (prologue s)) := by
  obtain ⟨_, save⟩ := run.before
  obtain ⟨_, clamp⟩ := run.scalar
  obtain ⟨_, coordinate⟩ := run.coordinate
  obtain ⟨_, init⟩ := run.points
  have stack := LinkedReplay.ofLocal save .ladder (checkStraightLine_permitted entry_bytes.1)
  have scalar := LinkedReplay.ofLocal clamp .ladder (checkStraightLine_permitted entry_bytes.2.1)
  have input := LinkedReplay.ofLocal coordinate .ladder (checkStraightLine_permitted entry_bytes.2.2.1)
  have points := LinkedReplay.ofLocal init .ladder (checkStraightLine_permitted entry_bytes.2.2.2)
  exact ⟨_, stack.append (scalar.append (input.append points))⟩

theorem AffineRun.linked {base : BitVec 64} {s out : Arm64.State}
    (run : AffineRun base s out) : ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, _, inverse, product, _, _, _, load, reduce⟩ := run.path
  obtain ⟨_, inv⟩ := inverse.linked
  obtain ⟨_, mul⟩ := product.linked
  have loadPath := LinkedReplay.ofLocal load .ladder (checkStraightLine_permitted load_replay_bytes)
  have reducePath := LinkedReplay.ofLocal reduce .ladder (checkStraightLine_permitted reduce_replay_bytes)
  exact ⟨_, inv.append (mul.append (loadPath.append reducePath))⟩

theorem FinishRun.linked {base : BitVec 64} {s out : Arm64.State} {last : Bool}
    (run : FinishRun base s out last) : ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, mask⟩ := run.maskPath
  obtain ⟨_, swap, projective⟩ := run.path
  obtain ⟨_, swaps⟩ := swap.linked
  obtain ⟨_, affine⟩ := projective.linked
  have step := LinkedReplay.ofLocal mask .ladder (checkStraightLine_permitted final_mask_replay_bytes)
  exact ⟨_, step.append (swaps.append affine)⟩

theorem BodyRun.linked {base : BitVec 64} {s out : Arm64.State} {scalar u : Crypto.X25519.Add.FieldElement}
    (run : BodyRun base s out scalar u) : ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, _, _, rounds, finish, output⟩ := run.path
  obtain ⟨_, loop⟩ := rounds.linked
  obtain ⟨_, product⟩ := finish.linked
  have outputPath := LinkedReplay.ofLocal output .ladder (output_forms _)
  exact ⟨_, loop.append (product.append outputPath)⟩

theorem NativeResult.linked {base : BitVec 64} {c : Caller base} {out : Arm64.State}
    (run : NativeResult c out) : ∃ events, LinkedReplay base c.cpu events out := by
  obtain ⟨_, entry, body, _, _, tail⟩ := run.path
  obtain ⟨_, entered⟩ := entry.linked
  obtain ⟨_, advanced⟩ := body.linked
  have leave := LinkedReplay.ofLocal tail .ladder (checkStraightLine_permitted epilogue_replay_bytes)
  exact ⟨_, entered.append (advanced.append leave)⟩

end Crypto.X25519.Ladder.ARM64
