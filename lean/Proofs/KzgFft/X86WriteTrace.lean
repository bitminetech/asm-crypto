import Proofs.KzgFft.X86Ordinary
import Proofs.KzgFft.X86Half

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

theorem Ready.wordOut {z : Region} (h : Ready c s) (o : Output c.req c.frame z)
    (i : Nat) (hi : i+8 ≤ 32) :
    ∀ p, DataByte ⟨true,z.base + BitVec.ofNat 64 i,8⟩ p → canonical p = true ∧ c.auth.writable p := by
  rintro _ ⟨j,hj,rfl⟩
  apply h.write
  apply Or.symm
  apply o.writable
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ o.valid _ (by rw [o.width];change j < 8 at hj;omega)


def shifted (s : Cpu) (k : ShiftKind) (r : GPR) := step ⟨.shift k .q (.reg r) .cl,3⟩ s

theorem shift_simple (s : Cpu) (k : ShiftKind) (r : GPR) (live : s.ms = none) :
    let out := step ⟨.shift k .q (.reg r) .cl,3⟩ s
    let d := (s.regs.get .rcx).toNat % 64
    let v := s.regs.get r
    let val := match k with
      | .shl => v <<< d
      | .shr => v >>> d
      | .sar => Value.sar .q v d
    out = {s with regs := s.regs.set r val, rip := s.rip + 3#64, flags := (shifted s k r).flags, oracle := (shifted s k r).oracle} := shift_effect s k r live

theorem half_grants (h : Running c s) : DataGrants c.auth halfWrite s := by
  have o := h.active.ready.layout.temporary
  have w := h.active.ready.wordOut o
  have ok (i : Nat) (hi : i+8 ≤ 32) :
      ∀ p, DataByte ⟨true,s.regs.get .rsp + BitVec.ofNat 64 i,8⟩ p → canonical p = true ∧ c.auth.writable p := by
    rw [h.regs.stack]
    exact w i hi
  rw [halfWrite_bytes]
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[⟨true,s.regs.get .rsp + 0#64,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rsp + 8#64,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rsp + 16#64,8⟩],?_,?_⟩,⟨[⟨true,s.regs.get .rsp + 24#64,8⟩],?_,?_⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,if_true]
      first
      | exact ok 0 (by decide)
      | exact ok 8 (by decide)
      | exact ok 16 (by decide)
      | exact ok 24 (by decide)
    | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
        [shift_simple,step_mov_reg_imm,step_sub_reg_reg,step_xor_reg_reg,step_mov_mem_reg,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem half_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace halfWrite s = parentTrace halfWrite t ∧ (parentTrace halfWrite s).length ≤ 10 := by

  simp (config := {decide := true}) (disch := first | exact h.live | exact k.live | rfl | decide)
    [halfWrite_bytes,halfWriteOps,parentTrace,pc,sp,Crypto.P256.PointMul.X86_64.observes,
    Crypto.P256.PointMul.X86_64.negate,shift_simple,step_mov_reg_imm,step_sub_reg_reg,step_xor_reg_reg,step_mov_mem_reg,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

#print axioms half_trace
end Crypto.Kzg.Fft.X86_64
