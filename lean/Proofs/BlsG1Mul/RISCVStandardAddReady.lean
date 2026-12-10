import Proofs.BlsG1Mul.RISCVStandardAddEntryExact
import Proofs.BlsG1Mul.RISCVStandardAddPhase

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

def addHead (s : CPU) :=
  observations addArgs s ++ observations [linkedCall Crypto.BlsG1MulProfileImage.riscvAddDelta 184] (execute addArgs s)

structure AddReady (entry s : CPU) (p q : G1 Fp) : Prop where
  path : Replay (imagesAt entry) s (addHead s) (addEntry s)
  pc : (addEntry s).pc = addBase entry.pc
  ra : (addEntry s).reg 1#5 = entry.pc + 188#64
  sp : (addEntry s).reg 2#5 = s.reg 2#5
  first : (addEntry s).reg 10#5 = (addEntry s).reg 2#5 + 288#64
  second : (addEntry s).reg 11#5 = (addEntry s).reg 2#5 + 144#64
  output : (addEntry s).reg 12#5 = (addEntry s).reg 2#5
  memory : (addEntry s).mem = s.mem
  work : WorkspaceRights (addEntry s)
  aligned : ((addEntry s).reg 2#5).toNat % 16 = 0
  returnAligned : ((addEntry s).reg 1#5).toNat % 2 = 0
  code : AddCode (addEntry s)
  left : pointValue (addEntry s).mem ((addEntry s).reg 2#5 + 288#64) = coordinates p
  right : pointValue (addEntry s).mem ((addEntry s).reg 2#5 + 144#64) = coordinates q

theorem add_ready (entry s : CPU) {p q : G1 Fp}
    (pc : s.pc = entry.pc + 178#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (left : pointValue s.mem (s.reg 2#5 + 288#64) = coordinates p)
    (right : pointValue s.mem (s.reg 2#5 + 144#64) = coordinates q) :
    AddReady entry s p q := by
  let call := addEntry s
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  obtain ⟨path, callPC, callRA, callSP, callFirst, callSecond, callOutput, callMem⟩ :=
    add_entry_exact entry s code.loaded executable pc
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
  have first : call.reg 10#5 = call.reg 2#5 + 288#64 := by rw [callFirst, callSP]
  have second : call.reg 11#5 = call.reg 2#5 + 144#64 := by rw [callSecond, callSP]
  have output : call.reg 12#5 = call.reg 2#5 := by rw [callOutput, callSP]
  have leftCall : pointValue call.mem (call.reg 2#5 + 288#64) = coordinates p := by rw [callMem, callSP]; exact left
  have rightCall : pointValue call.mem (call.reg 2#5 + 144#64) = coordinates q := by rw [callMem, callSP]; exact right
  exact ⟨path, callPC, callRA, callSP, first, second, output, callMem, work, aligned, retEven,
    codeCall.add_at_call entry call callPC, leftCall, rightCall⟩

#print axioms add_ready
end Crypto.BlsG1Mul.Standard.RISCV64
