import Proofs.KzgFft.X86WritePath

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

theorem index_grants (h : Running c s) : DataGrants c.auth indices s := by
  have r := h.active.ready
  have inside (w : Bool) (i : Nat) (lo : 32 ≤ i) (hi : i ≤ 48) :
      ∀ p, DataByte ⟨w,s.regs.get .rsp + BitVec.ofNat 64 i,8⟩ p → c.frame.area.Contains p := by
    rw [h.regs.stack]
    rintro _ ⟨j,hj,rfl⟩
    have z := space r.layout lo hi
    apply z.inside
    rw [cell_eq]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ (cell_eq _ _ ▸ z.valid) j hj
  rw [indices_bytes]
  refine ⟨⟨[⟨false,s.regs.get .rsp + 32#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 40#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 48#64,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first
      | exact fun p hp => r.read p (.inr (inside false 32 (by decide) (by decide) p hp))
      | exact fun p hp => r.write p (.inl (inside true 40 (by decide) (by decide) p hp))
      | exact fun p hp => r.write p (.inl (inside true 48 (by decide) (by decide) p hp))
    | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
        [step_mov_reg_mem,step_mov_reg_reg,shift_simple,step_mov_reg_imm,step_lea,step_and_reg_reg,
      inc_step,step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem index_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace indices s = parentTrace indices t ∧ (parentTrace indices s).length ≤ 24 := by
  simp (config := {decide := true}) (disch := first | exact h.live | exact k.live | rfl | decide)
    [sp,indices_bytes,indicesOps,parentTrace,pc,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,shift_simple,step_mov_reg_imm,step_lea,step_and_reg_reg,
      inc_step,step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg]

theorem direction_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.rip = t.rip) (inv : c.req.inverse = d.req.inverse) :
    parentTrace direction s = parentTrace direction t ∧ (parentTrace direction s).length ≤ 2 := by
  simp (config := {decide := true}) (disch := first | exact h.live | exact k.live | rfl | decide)
    [step_test_reg_reg,direction_bytes,directionOps,parentTrace,pc,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem invert_trace (pc : s.rip = t.rip) (hs : s.ms = none) (ht : t.ms = none) :
    parentTrace invertIndex s = parentTrace invertIndex t ∧ (parentTrace invertIndex s).length ≤ 5 := by
  simp (config := {decide := true}) (disch := first | exact hs | exact ht | rfl | decide)
    [step_mov_reg_reg,step_sub_reg_reg,step_lea,invertIndex_bytes,invertIndexOps,parentTrace,pc,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

#print axioms index_trace
end Crypto.Kzg.Fft.X86_64
