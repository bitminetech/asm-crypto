import Proofs.Ed25519PublicKey.ARM64PointSelectLoop

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

def MulPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (pointMulProgram base) s code events out ∧ code.all Crypto.Poly1305.ARM64.localInstruction = true

theorem MulPath.trans {base : Word} {s mid out : Arm64.State}
    (first : MulPath base s mid) (last : MulPath base mid out) : MulPath base s out := by
  obtain ⟨a, e, left, aa⟩ := first
  obtain ⟨b, f, right, ba⟩ := last
  exact ⟨a ++ b, e ++ f, left.append right, by simp [aa, ba]⟩

theorem MulPath.keepCode {base : Word} {s out : Arm64.State}
    (path : MulPath base s out) (code : (pointMulProgram base).CodeLoaded s.mem) :
    (pointMulProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, checked, forms⟩ := path
  exact checked.keeps_code forms code

theorem MulPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (decoded : Crypto.Poly1305.ARM64.checkStraightLine pointMulProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (pointMulProgram base).CodeLoaded s.mem)
    (ready : (runDecoded code s).status = .Running) : MulPath base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay decoded pc loaded ready
  exact ⟨code, events, ran, checkStraightLine_permitted decoded⟩

private theorem selector_checked : Crypto.Poly1305.ARM64.checkStraightLine pointMulProgram 264 mulSelectWord = true :=
  pointMul_decodes.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectPrefix_replays (base : Word) (s : Arm64.State) (bit : Bool) (inv : SelectInput s bit)
    (pc : s.pc = base + 264#64) (loaded : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) (n : Nat) (bound : n ≤ 16) : MulPath base s (selectPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s live, rfl⟩
  | succ n ih =>
    let mid := selectPrefix s n
    have before := selectPrefix_effect s bit inv n (by omega)
    have after := selectPrefix_effect s bit inv (n+1) bound
    have here : mid.pc = base + 264#64 := by
      rw [show mid.pc = _ from before.pc, if_pos (by omega), BitVec.add_zero, pc]
    have prev := ih (by omega)
    have localRun := MulPath.fragment selector_checked here (prev.keepCode loaded) (after.status.trans live)
    exact prev.trans localRun

end Crypto.Ed25519.PublicKey.ARM64
