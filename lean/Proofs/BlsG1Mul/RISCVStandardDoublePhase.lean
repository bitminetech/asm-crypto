import Proofs.BlsG1Mul.RISCVStandardCodePreserved
import Proofs.BlsG1Mul.RISCVStandardChildFrame
import Proofs.BlsG1Mul.RISCVStandardCallSaved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure LoopRegisters (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  result : t.reg 9#5 = s.reg 9#5
  scalar : t.reg 18#5 = s.reg 18#5
  index : t.reg 19#5 = s.reg 19#5
  point : t.reg 20#5 = s.reg 20#5
  literal : t.reg 21#5 = s.reg 21#5

theorem double_phase (entry s : CPU) {p : G1 Fp}
    (pc : s.pc = entry.pc + 78#64) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (code : CodeState entry s)
    (point : pointValue s.mem (s.reg 2#5) = coordinates p) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 86#64 ∧ LoopRegisters s out ∧
      pointValue out.mem (s.reg 2#5 + 288#64) = coordinates p.double ∧
      WorkspaceRights out ∧ CodeState entry out ∧
      (∀ addr, ¬(activeStack s).Contains addr → out.mem.cells addr = s.mem.cells addr) := by
  let call := doubleEntry s
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) i (by omega)
  obtain ⟨head, path, callPC, callRA, callSP, callInput, callOutput, callMem⟩ :=
    double_entry entry s code.loaded executable pc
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
  obtain ⟨out, tail, body, transcript, result, returned, zero, outside⟩ :=
    double_group_child entry call work aligned retEven input output (codeCall.double_at_call entry call callPC) callPC group
  have saved := double_entry_saved s
  have frameBody := double_frame_workspace call out work.valid output outside
  have fullFrame (addr) (away : ¬(activeStack s).Contains addr) : out.mem.cells addr = s.mem.cells addr := by
    have region : activeStack call = activeStack s := by unfold activeStack; rw [callSP]
    exact (frameBody addr (by rwa [region])).trans (frameHead addr)
  have outSP : out.reg 2#5 = s.reg 2#5 := returned.sp.trans callSP
  have bodyWork := workspace_rights_preserved entry call out body work returned.sp
  have bodyCode := code_state_preserved entry call out body returned.sp frameBody codeCall
  have pcOut : out.pc = entry.pc + 86#64 := returned.pc.trans callRA
  have regs : LoopRegisters s out := by
    refine ⟨outSP, ?_, ?_, ?_, ?_, ?_⟩
    · exact (returned.saved ⟨2, by decide⟩).trans saved.1
    · exact (returned.saved ⟨3, by decide⟩).trans saved.2.1
    · exact (returned.saved ⟨4, by decide⟩).trans saved.2.2.1
    · exact (returned.saved ⟨5, by decide⟩).trans saved.2.2.2.1
    · exact (returned.saved ⟨6, by decide⟩).trans saved.2.2.2.2
  refine ⟨out,head ++ tail,path.append body,pcOut,regs,?_,bodyWork,bodyCode,fullFrame⟩
  change pointValue out.mem (call.reg 2#5 + 288#64) = coordinates p.double at result
  rw [callSP] at result
  exact result

#print axioms double_phase
end Crypto.BlsG1Mul.Standard.RISCV64
