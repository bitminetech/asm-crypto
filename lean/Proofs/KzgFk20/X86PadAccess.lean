import Proofs.KzgFk20.X86PadFinish
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_reg_q)

structure PermittedPad (auth : Authority) (c : Pad) : Prop where
  read : ∀ j, j < 6 → MayRead auth (c.source j)
  write : ∀ j, j < 18 → MayWrite auth (c.target j)

variable {auth : Authority}

theorem grants_append (one other : List Instr) (s : Cpu) :
    Grants auth (one ++ other) s ↔ Grants auth one s ∧ Grants auth other (execute one s) := by
  induction one generalizing s with
  | nil => simp [Grants, execute]
  | cons op tail ih =>
    simp only [List.cons_append, Grants, ih, execute, List.foldl_cons, and_assoc]

theorem firstAxis_grants : Grants auth firstAxis s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem firstAxis_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace firstAxis s = parentTrace firstAxis t ∧ (parentTrace firstAxis s).length = 4 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [firstAxis,padOps,pc,
    parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_cmp_reg_reg,product_rsi_r15_144]

theorem secondAxis_grants : Grants auth secondAxis s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem secondAxis_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace secondAxis s = parentTrace secondAxis t ∧ (parentTrace secondAxis s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [secondAxis,padOps,pc,
    parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_cmp_reg_reg,product_rsi_r15_144]

theorem lastAxis_grants : Grants auth lastAxis s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem lastAxis_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace lastAxis s = parentTrace lastAxis t ∧ (parentTrace lastAxis s).length = 2 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [lastAxis,padOps,pc,
    parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_mem,step_mov_reg_reg,step_mov_reg_imm,step_lea,step_and_reg_reg,
    step_add_reg_reg,step_shift_reg_nonzero,step_mov_mem_reg,step_test_reg_reg,step_xor_reg_reg,
    step_sub_reg_reg,step_cmp_reg_reg,product_rsi_r15_144]

theorem load_access (s : Cpu) (d : Val) (n : Nat) :
    accessList s (loadWord .rax .rcx d n) = some [⟨false,s.regs.get .rcx+d,8⟩] := by
  change Crypto.Poly1305.X86_64.localAccesses s (loadWord .rax .rcx d n) = _
  simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem write_access (s : Cpu) (base : GPR) (d : Val) (n : Nat) :
    accessList s ⟨.mov .q (.mem {base := some base,disp := d}) (.reg .rax),n⟩ =
      some [⟨true,s.regs.get base+d,8⟩] := by
  change Crypto.Poly1305.X86_64.localAccesses s
    ⟨.mov .q (.mem {base := some base,disp := d}) (.reg .rax),n⟩ = _
  simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem AtWord.copy_allowed (h : AtWord o c s i j off) (p : PermittedPad auth c)
    (axis : i = 0 ∨ i = 6) (hj : j < 6) (n : Nat) :
    Grants auth (copyWord (word (8*j)) n) s := by
  refine ⟨⟨_,load_access _ _ _,?_⟩,⟨_,write_access _ _ _ _,?_⟩,trivial⟩
  · intro u hu;obtain rfl := List.mem_singleton.mp hu
    rw [h.src (by omega)]
    exact p.read j hj
  · intro u hu;obtain rfl := List.mem_singleton.mp hu
    rw [load_word_effect _ _ _ _ _ h.kept.live]
    have dst : s.regs.get .rdx + word (8*j) = c.target (i+j) := by
      rw [h.dst (by omega),Pad.target,Pad.target,wordAt,wordAt,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
    simp (config := {decide := true}) [Regs.get_set_ne,dst]
    exact p.write _ (by omega : i+j < 18)

theorem AtWord.clear_allowed (h : AtWord o c s 12 j off) (p : PermittedPad auth c)
    (hj : j < 6) : Grants auth zeroWord s := by
  refine ⟨⟨_,write_access s .rcx 0 3,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  intro u hu;obtain rfl := List.mem_singleton.mp hu
  simp [h.clear rfl]
  exact p.write _ (by omega : 12+j < 18)

theorem copyWord_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx)
    (d : Val) (n : Nat) :
    parentTrace (copyWord d n) s = parentTrace (copyWord d n) t ∧
      (parentTrace (copyWord d n) s).length = 2 := by
  simp only [copyWord,parentTrace,observation (load_access _ _ _),observation (write_access _ _ _ _)]
  rw [load_word_effect _ _ _ _ _ ls,load_word_effect _ _ _ _ _ lt]
  simp (config := {decide := true}) [pc,src,dst,Regs.get_set_ne]

theorem zeroWord_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (dst : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace zeroWord s = parentTrace zeroWord t ∧ (parentTrace zeroWord s).length = 2 := by
  simp only [zeroWord,parentTrace,observation (write_access _ .rcx 0 3)]
  rw [store_reg_q _ .rcx .rax 0 3 ls,store_reg_q _ .rcx .rax 0 3 lt]
  simp [pc,dst,observes_eq,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses]

end Crypto.Kzg.Fk20.X86_64
