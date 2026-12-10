import Proofs.BlsG1Add.X86StandardScan
import Proofs.BlsG1Add.X86StandardSelectPath

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append dataAccesses)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem read_access (a : Authority) (p : Val) (rights : ReadWord a p) :
    ∀ x ∈ ([⟨false,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact rights _ width

private theorem load_rdx (s : Cpu) (live : s.ms = none) :
    (step ⟨.mov .q (.reg .r8) (readAt .rcx),3⟩ s).regs.get .rdx = s.regs.get .rdx := by
  simp [readAt,fromReg,Op.lockIllegal,X86.Operand.locked,step,Cpu.stopped,live,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,wellFormed2,X86.Operand.isMem,
    Ea.addr,Ea.offset,Value.writeView_q,Regs.get_set_ne]

theorem scan_grants (compare : Bool) (a : Authority) (s : Cpu) (live : s.ms = none)
    (left : ReadWord a (s.regs.get .rcx))
    (right : compare = true → ReadWord a (s.regs.get .rdx)) :
    DataGrants a (scanner compare) s := by
  cases compare
  · refine ⟨⟨_,?_,read_access _ _ left⟩,⟨[],rfl,by simp⟩,trivial⟩
    simp [readAt,fromReg,dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]
  · refine ⟨⟨_,?_,read_access _ _ left⟩,⟨_,?_,read_access _ _ (right rfl)⟩,
      ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · simp [readAt,fromReg,dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]
    · have eq := load_rdx s live
      change (some [⟨false,(step ⟨.mov .q (.reg .r8) (readAt .rcx),3⟩ s).regs.get .rdx + 0#64+0#64,8⟩] :
        Option (List DataAccess)) = some [⟨false,s.regs.get .rdx,8⟩]
      rw [eq,BitVec.add_zero,BitVec.add_zero]

theorem scan_path_grants (compare : Bool) (a : Authority) (s : Cpu) (live : s.ms = none)
    (n : Nat) (within : n ≤ 6)
    (left : ∀ i : Fin 6, ReadWord a (s.regs.get .rcx+BitVec.ofNat 64 (8 * i.val)))
    (right : compare = true → ∀ i : Fin 6, ReadWord a (s.regs.get .rdx+BitVec.ofNat 64 (8 * i.val))) :
    DataGrants a (repeatScan compare n) s := by
  induction n with
  | zero => trivial
  | succ k ih =>
    rw [repeatScan,data_grants_append]
    have facts := scan_facts compare s live k
    refine ⟨ih (by omega),scan_grants compare a _ facts.live ?_ ?_⟩
    · rw [facts.left]
      exact left ⟨k,by omega⟩
    · intro yes
      rw [facts.right,if_pos yes]
      exact right yes ⟨k,by omega⟩

theorem scan_reduce (compare : Bool) (s : Cpu) (empty : s.regs.get .rax = 0#64) :
    scanPrefix compare s 6 =
      (if compare then xorWords (readWords (byteView s.mem) (s.regs.get .rcx))
          (readWords (byteView s.mem) (s.regs.get .rdx))
        else readWords (byteView s.mem) (s.regs.get .rcx)).orReduce := by
  cases compare <;>
    simp [scanPrefix,empty,xorWords,readWords,Words.orReduce,byteView_read64,BitVec.or_assoc]

end Crypto.BlsG1Add.Standard.X86_64
