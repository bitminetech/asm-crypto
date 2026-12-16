import Proofs.KzgFft.X86Joint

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

inductive Edge where
  | start
  | stageGuard
  | reset
  | pairNext
  | stageNext
  | inverseGuard
  | scaleStart
  | scaleNext

namespace Edge

def code : Edge → List Instr
  | .start => Crypto.Kzg.Fft.X86_64.start
  | .stageGuard => Crypto.Kzg.Fft.X86_64.stageGuard
  | .reset => Crypto.Kzg.Fft.X86_64.reset
  | .pairNext => Crypto.Kzg.Fft.X86_64.pairNext
  | .stageNext => Crypto.Kzg.Fft.X86_64.stageNext
  | .inverseGuard => Crypto.Kzg.Fft.X86_64.inverseGuard
  | .scaleStart => Crypto.Kzg.Fft.X86_64.scaleStart
  | .scaleNext => Crypto.Kzg.Fft.X86_64.scaleNext

def entry : Edge → Nat
  | .start => 38
  | .stageGuard => 47
  | .reset => 56
  | .pairNext => 257
  | .stageNext => 286
  | .inverseGuard => 298
  | .scaleStart => 362
  | .scaleNext => 433

def result (e : Edge) (s : Cpu) := execute e.code s
def trace (e : Edge) (s : Cpu) := parentTrace e.code s
variable {c : Context} {s t : Cpu}

theorem checked (adx : Bool) (e : Edge) : checkFragment adx e.entry e.code = true := by
  cases e with
  | start => exact (fragments adx).startOK
  | stageGuard => exact (fragments adx).stageGuardOK
  | reset => exact (fragments adx).resetOK
  | pairNext => exact (fragments adx).pairNextOK
  | stageNext => exact (fragments adx).stageNextOK
  | inverseGuard => exact (fragments adx).inverseGuardOK
  | scaleStart => exact (fragments adx).scaleStartOK
  | scaleNext => exact (fragments adx).scaleNextOK

theorem grants (h : Running c s) (e : Edge) : DataGrants c.auth e.code s := by
  have ready := h.active.ready
  have inside (w : Bool) : ∀ p, DataByte ⟨w,counter s,8⟩ p → c.frame.area.Contains p := by
    rw [counter,h.regs.stack]
    rintro _ ⟨j,hj,rfl⟩
    have z := space ready.layout (d := 32) (by decide) (by decide)
    apply z.inside
    rw [cell_eq]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ (cell_eq _ _ ▸ z.valid) j hj
  cases e with
  | start =>
    rw [code,start_bytes]
    refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | stageGuard =>
    rw [code,stageGuard_bytes]
    refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | reset =>
    rw [code,reset_bytes]
    refine ⟨⟨[⟨true,counter s,8⟩],?_,?_⟩,trivial⟩
    all_goals
      first
      | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
        first
        | exact fun p hp => ready.read p (.inr (inside false p hp))
        | exact fun p hp => ready.write p (.inl (inside true p hp))
      | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
          [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
          Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
          counter,step_mov_reg_mem,step_add_operand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]
  | pairNext =>
    rw [code,pairNext_bytes]
    refine ⟨⟨[⟨false,counter s,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[⟨true,counter s,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    all_goals
      first
      | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
        first
        | exact fun p hp => ready.read p (.inr (inside false p hp))
        | exact fun p hp => ready.write p (.inl (inside true p hp))
      | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
          [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
          Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
          counter,step_mov_reg_mem,step_add_operand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]
  | stageNext =>
    rw [code,stageNext_bytes]
    refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | inverseGuard =>
    rw [code,inverseGuard_bytes]
    refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | scaleStart =>
    rw [code,scaleStart_bytes]
    refine ⟨⟨[],rfl,by simp⟩,trivial⟩
  | scaleNext =>
    rw [code,scaleNext_bytes]
    refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem path (e : Edge) (h : Running c s)
    (pc : s.rip = c.base + BitVec.ofNat 64 e.entry)
    (live : (e.result s).ms = none) :
    c.Path s (e.trace s) (e.result s) := by
  have r := h.active.ready
  exact .main (fragment_replay (e.checked c.adx) pc r.code r.rights (grants h e) live)

theorem equal_trace (e : Edge) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    e.trace s = e.trace t ∧ (e.trace s).length ≤ 8 := by
  cases e <;> simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [trace,code,
    start_bytes,startOps,
    stageGuard_bytes,stageGuardOps,
    reset_bytes,resetOps,
    pairNext_bytes,pairNextOps,
    stageNext_bytes,stageNextOps,
    inverseGuard_bytes,inverseGuardOps,
    scaleStart_bytes,scaleStartOps,
    scaleNext_bytes,scaleNextOps,
    parentTrace,pc,sp,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    step_mov_reg_mem,step_mov_mem_reg,step_add_operand,step_cmp_reg_reg,step_test_reg_reg,
    step_shift_reg_nonzero,step_mov_reg_reg,step_xor_reg_reg,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]
  all_goals repeat first | rfl | constructor

end Edge
end Crypto.Kzg.Fft.X86_64
