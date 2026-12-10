import Proofs.BlsG1Mul.RISCVStandardFinalSaved
import Proofs.BlsG1Mul.RISCVStandardFinalChild
import Proofs.BlsG1Mul.RISCVStandardCodePreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_phase (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 194#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (lit : LiteralResources (finalEntry s)) (dst : FinalOutputResources (finalEntry s))
    (point : pointValue s.mem (s.reg 2#5) = coordinates p) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 204#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 9#5) = coordinates (p.add G1.zero) ∧
      (∀ addr, ¬(activeStack s).Contains addr → ¬(pointRegion (s.reg 9#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  let call := finalEntry s
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  obtain ⟨head, path, callPC, callRA, callSP, callFirst, callSecond, callOutput, callMem⟩ :=
    final_entry entry s code.loaded executable pc
  have saved := final_entry_saved s
  have frameHead (addr) : call.mem.cells addr = s.mem.cells addr := by rw [callMem]
  have work := workspace_rights_preserved entry s call path rights callSP
  have codeCall := code_state_preserved entry s call path callSP (fun addr _ => frameHead addr) code
  have aligned : (call.reg 2#5).toNat % 16 = 0 := by rw [callSP]; exact sp
  have baseEven := code.grants.even .main
  change entry.pc.toNat % 2 = 0 at baseEven
  have retEven : (call.reg 1#5).toNat % 2 = 0 := by
    rw [callRA, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    simp only [BitVec.toNat_ofNat]
    omega
  have first : call.reg 10#5 = call.reg 2#5 := by rw [callFirst, callSP]
  have second : call.reg 11#5 = call.reg 21#5 := by rw [callSecond, saved.2.2.2.2]
  have output : call.reg 12#5 = call.reg 9#5 := by rw [callOutput, saved.1]
  have left : pointValue call.mem (call.reg 2#5) = coordinates p := by rw [callMem, callSP]; exact point
  have right : pointValue call.mem (call.reg 21#5) = coordinates (G1.zero : G1 Fp) :=
    infinity_point_of_model call.mem _ lit.loaded
  obtain ⟨out, tail, body, value, returned, zero, outside⟩ :=
    final_group_child entry call work aligned retEven first second output
      (codeCall.add_at_call entry call callPC) lit dst callPC left right
  have frame (addr) (away : ¬(activeStack s).Contains addr)
      (outAway : ¬(pointRegion (s.reg 9#5)).Contains addr) :
      out.mem.cells addr = s.mem.cells addr := by
    apply (outside addr ?_).trans (frameHead addr)
    intro hit
    change (pointRegion (call.reg 12#5)).Contains addr ∨
      (Crypto.BlsG1Add.Standard.RISCV64.stackRegion call).Contains addr at hit
    rcases hit with h | h
    · apply outAway
      rw [output, saved.1] at h
      exact h
    · apply away
      have stackHit := add_stack_inside call work.valid addr h
      have same : activeStack call = activeStack s := by unfold activeStack; rw [callSP]
      rwa [same] at stackHit
  refine ⟨out, head ++ tail, path.append body, returned.pc.trans callRA,
    returned.sp.trans callSP, ?_, zero, ?_, frame⟩
  · exact (returned.saved ⟨2, by decide⟩).trans saved.1
  · rw [saved.1] at value
    exact value

#print axioms final_phase
end Crypto.BlsG1Mul.Standard.RISCV64
