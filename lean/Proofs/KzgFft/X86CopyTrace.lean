import Proofs.KzgFft.X86LocatePair

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

private theorem full64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def scaleAddress (s : Cpu) := (s.regs.get .r14 <<< 5) + s.regs.get .rbx

theorem Ready.wordIn {z : Region} (h : Ready c s) (o : Block c.req c.frame z)
    (i : Nat) (hi : i+8 ≤ 32) :
    ∀ p, DataByte ⟨false,z.base + BitVec.ofNat 64 i,8⟩ p → canonical p = true ∧ c.auth.readable p := by
  rintro _ ⟨j,hj,rfl⟩
  apply h.read
  apply o.readable
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ o.valid _ (by rw [o.width];change j < 8 at hj;omega)


theorem copy_grants (h : Running c s) {j : Nat} (hj : j < c.req.n)
    (eq : localWord s 40 = (slot c.req.state j).base) : DataGrants c.auth copy s := by
  have r := h.active.ready
  have read (i : Nat) (hi : i+8 ≤ 32) : ∀ p, DataByte ⟨false,(s.regs.get .rsp + 56#64) + BitVec.ofNat 64 i,8⟩ p →
      canonical p = true ∧ c.auth.readable p := by
    rw [h.regs.stack]
    exact r.wordIn r.layout.accumulator.toBlock i hi
  have write (i : Nat) (hi : i+8 ≤ 32) : ∀ p, DataByte ⟨true,localWord s 40 + BitVec.ofNat 64 i,8⟩ p →
      canonical p = true ∧ c.auth.writable p := by
    rw [eq]
    exact r.wordOut (r.layout.state hj) i hi

  have first : ∀ p, DataByte ⟨false,s.regs.get .rsp + 40#64,8⟩ p →
      canonical p = true ∧ c.auth.readable p := by
    rw [h.regs.stack]
    rintro _ ⟨j,hj,rfl⟩
    have z := space r.layout (d := 40) (by decide) (by decide)
    apply r.read
    right
    apply z.inside
    rw [cell_eq]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ (cell_eq _ _ ▸ z.valid) j hj
  rw [copy_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + 40#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp + 56#64) + 0#64,8⟩],?_,?_⟩,⟨[⟨true,localWord s 40 + 0#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp + 56#64) + 8#64,8⟩],?_,?_⟩,⟨[⟨true,localWord s 40 + 8#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp + 56#64) + 16#64,8⟩],?_,?_⟩,⟨[⟨true,localWord s 40 + 16#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp + 56#64) + 24#64,8⟩],?_,?_⟩,⟨[⟨true,localWord s 40 + 24#64,8⟩],?_,?_⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first
      | exact first
      | exact read 0 (by decide)
      | exact read 8 (by decide)
      | exact read 16 (by decide)
      | exact read 24 (by decide)
      | exact write 0 (by decide)
      | exact write 8 (by decide)
      | exact write 16 (by decide)
      | exact write 24 (by decide)
    | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
        [step_mov_reg_mem,step_mov_mem_reg,step_mov_reg_reg,step_shift_reg_nonzero,step_add_reg_reg,
      Cpu.getReg,Cpu.readMem,Value.writeView,Value.trunc,Size.mask,Regs.get_set_same,Flags.addResult,
      Flags.shiftCount,full64,scaleAddress,localWord,BitVec.add_assoc,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem copy_trace (hs : s.ms = none) (ht : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (addr : localWord s 40 = localWord t 40) :
    parentTrace copy s = parentTrace copy t ∧ (parentTrace copy s).length ≤ 12 := by
  simp (config := {decide := true}) (disch := first | exact hs | exact ht | rfl | decide)
    [copy_bytes,copyOps,pc,parentTrace,Crypto.P256.PointMul.X86_64.observes,
      Crypto.P256.PointMul.X86_64.negate,step_mov_reg_mem,step_mov_mem_reg,step_mov_reg_reg,step_shift_reg_nonzero,step_add_reg_reg,
      Cpu.getReg,Cpu.readMem,Value.writeView,Value.trunc,Size.mask,Regs.get_set_same,Flags.addResult,
      Flags.shiftCount,full64,scaleAddress,localWord,BitVec.add_assoc,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne] at addr ⊢
  all_goals simp only [sp] at addr ⊢ <;> simp [addr]

theorem scaleCopy_grants (h : Running c s) {j : Nat} (hj : j < c.req.n)
    (eq : scaleAddress s = (slot c.req.state j).base) : DataGrants c.auth scaleCopy s := by
  have r := h.active.ready
  have read (i : Nat) (hi : i+8 ≤ 32) : ∀ p, DataByte ⟨false,(s.regs.get .rsp) + BitVec.ofNat 64 i,8⟩ p →
      canonical p = true ∧ c.auth.readable p := by
    rw [h.regs.stack]
    exact r.wordIn r.layout.temporary.toBlock i hi
  have write (i : Nat) (hi : i+8 ≤ 32) : ∀ p, DataByte ⟨true,scaleAddress s + BitVec.ofNat 64 i,8⟩ p →
      canonical p = true ∧ c.auth.writable p := by
    rw [eq]
    exact r.wordOut (r.layout.state hj) i hi
  rw [scaleCopy_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨false,(s.regs.get .rsp) + 0#64,8⟩],?_,?_⟩,⟨[⟨true,scaleAddress s + 0#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp) + 8#64,8⟩],?_,?_⟩,⟨[⟨true,scaleAddress s + 8#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp) + 16#64,8⟩],?_,?_⟩,⟨[⟨true,scaleAddress s + 16#64,8⟩],?_,?_⟩,⟨[⟨false,(s.regs.get .rsp) + 24#64,8⟩],?_,?_⟩,⟨[⟨true,scaleAddress s + 24#64,8⟩],?_,?_⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first
      | exact read 0 (by decide)
      | exact read 8 (by decide)
      | exact read 16 (by decide)
      | exact read 24 (by decide)
      | exact write 0 (by decide)
      | exact write 8 (by decide)
      | exact write 16 (by decide)
      | exact write 24 (by decide)
    | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
        [step_mov_reg_mem,step_mov_mem_reg,step_mov_reg_reg,step_shift_reg_nonzero,step_add_reg_reg,
      Cpu.getReg,Cpu.readMem,Value.writeView,Value.trunc,Size.mask,Regs.get_set_same,Flags.addResult,
      Flags.shiftCount,full64,scaleAddress,localWord,BitVec.add_assoc,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem scaleCopy_trace (hs : s.ms = none) (ht : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (addr : scaleAddress s = scaleAddress t) :
    parentTrace scaleCopy s = parentTrace scaleCopy t ∧ (parentTrace scaleCopy s).length ≤ 12 := by
  simp (config := {decide := true}) (disch := first | exact hs | exact ht | rfl | decide)
    [scaleCopy_bytes,scaleCopyOps,pc,parentTrace,Crypto.P256.PointMul.X86_64.observes,
      Crypto.P256.PointMul.X86_64.negate,step_mov_reg_mem,step_mov_mem_reg,step_mov_reg_reg,step_shift_reg_nonzero,step_add_reg_reg,
      Cpu.getReg,Cpu.readMem,Value.writeView,Value.trunc,Size.mask,Regs.get_set_same,Flags.addResult,
      Flags.shiftCount,full64,scaleAddress,localWord,BitVec.add_assoc,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne] at addr ⊢
  all_goals simp only [sp] at addr ⊢ <;> simp [← BitVec.add_assoc,addr]

#print axioms copy_trace
#print axioms scaleCopy_trace
end Crypto.Kzg.Fft.X86_64
