import Proofs.BlsG1Mul.RISCVStandardFinalEntryExact
import Proofs.BlsG1Mul.RISCVStandardFinalPhase


namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def finalHead (s : CPU) :=
  observations finalArgs s ++ observations [linkedCall Crypto.BlsG1MulProfileImage.riscvAddDelta 200] (execute finalArgs s)

structure FinalCallReady (entry s : CPU) (p : G1 Fp) : Prop where
  path : Replay (imagesAt entry) s (finalHead s) (finalEntry s)
  pc : (finalEntry s).pc = addBase entry.pc
  ra : (finalEntry s).reg 1#5 = entry.pc + 204#64
  sp : (finalEntry s).reg 2#5 = s.reg 2#5
  first : (finalEntry s).reg 10#5 = (finalEntry s).reg 2#5
  second : (finalEntry s).reg 11#5 = (finalEntry s).reg 21#5
  output : (finalEntry s).reg 12#5 = (finalEntry s).reg 9#5
  memory : (finalEntry s).mem = s.mem
  work : WorkspaceRights (finalEntry s)
  aligned : ((finalEntry s).reg 2#5).toNat % 16 = 0
  returnAligned : ((finalEntry s).reg 1#5).toNat % 2 = 0
  code : AddCode (finalEntry s)
  left : pointValue (finalEntry s).mem ((finalEntry s).reg 2#5) = coordinates p

theorem final_call_ready (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 194#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (left : pointValue s.mem (s.reg 2#5) = coordinates p) :
    FinalCallReady entry s p := by
  let call := finalEntry s
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  obtain ⟨path, callPC, callRA, callSP, callFirst, callSecond, callOutput, callMem⟩ :=
    final_entry_exact entry s code.loaded executable pc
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
  have saved := final_entry_saved s
  have first : call.reg 10#5 = call.reg 2#5 := by rw [callFirst, callSP]
  have second : call.reg 11#5 = call.reg 21#5 := by rw [callSecond, saved.2.2.2.2]
  have output : call.reg 12#5 = call.reg 9#5 := by rw [callOutput, saved.1]
  have leftCall : pointValue call.mem (call.reg 2#5) = coordinates p := by rw [callMem, callSP]; exact left
  exact ⟨path, callPC, callRA, callSP, first, second, output, callMem, work, aligned, retEven,
    codeCall.add_at_call entry call callPC, leftCall⟩

#print axioms final_call_ready
end Crypto.BlsG1Mul.Standard.RISCV64
