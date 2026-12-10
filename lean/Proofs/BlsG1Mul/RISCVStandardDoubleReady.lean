import Proofs.BlsG1Mul.RISCVStandardDoubleEntryExact
import Proofs.BlsG1Mul.RISCVStandardDoublePhase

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

def doubleHead (s : CPU) :=
  observations doubleSetup s ++ observations [linkedCall Crypto.BlsG1MulProfileImage.riscvDoubleDelta 82] (execute doubleSetup s)

structure DoubleReady (entry s : CPU) (p : G1 Fp) : Prop where
  path : Replay (imagesAt entry) s (doubleHead s) (doubleEntry s)
  pc : (doubleEntry s).pc = doubleBase entry.pc
  ra : (doubleEntry s).reg 1#5 = entry.pc + 86#64
  sp : (doubleEntry s).reg 2#5 = s.reg 2#5
  input : (doubleEntry s).reg 10#5 = (doubleEntry s).reg 2#5
  output : (doubleEntry s).reg 11#5 = (doubleEntry s).reg 2#5 + 288#64
  memory : (doubleEntry s).mem = s.mem
  work : WorkspaceRights (doubleEntry s)
  aligned : ((doubleEntry s).reg 2#5).toNat % 16 = 0
  returnAligned : ((doubleEntry s).reg 1#5).toNat % 2 = 0
  code : DoubleCode (doubleEntry s)
  value : pointValue (doubleEntry s).mem ((doubleEntry s).reg 2#5) = coordinates p

theorem double_ready (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 78#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (point : pointValue s.mem (s.reg 2#5) = coordinates p) :
    DoubleReady entry s p := by
  let call := doubleEntry s
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  obtain ⟨path, callPC, callRA, callSP, callInput, callOutput, callMem⟩ :=
    double_entry_exact entry s code.loaded executable pc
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
  have input : call.reg 10#5 = call.reg 2#5 := by rw [callInput, callSP]
  have output : call.reg 11#5 = call.reg 2#5 + 288#64 := by rw [callOutput, callSP]
  have group : pointValue call.mem (call.reg 2#5) = coordinates p := by rw [callMem, callSP]; exact point
  exact ⟨path, callPC, callRA, callSP, input, output, callMem, work, aligned, retEven,
    codeCall.double_at_call entry call callPC, group⟩

#print axioms double_ready
end Crypto.BlsG1Mul.Standard.RISCV64
