import Proofs.KzgQuotientInDomain.X86Body

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def tickCode (b : Bool) := if b then advance else next
def tickAt (b : Bool) : Nat := if b then 307 else 103
def tickOut (b : Bool) : Nat := if b then 334 else 126
def tickBack (b : Bool) := startPC (if b then .diff else .sub)
def destination (b : Bool) (i : Nat) := if i + 1 < 4096 then tickBack b else tickOut b

def tickEvents (b : Bool) (s : Cpu) := parentTrace (tickCode b) s
def tick (b : Bool) (s : Cpu) := execute (tickCode b) s

theorem tick_test (hi : i < 4096) :
    (BitVec.ofNat 64 i + 1#64 < 4096#64) ↔ i + 1 < 4096 := by
  rw [BitVec.lt_def,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem tick_public (b : Bool) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    tickEvents b s = tickEvents b t ∧ (tickEvents b s).length ≤ 5 := by
  cases b <;> simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide)
    [tickEvents,tickCode,next_bytes,nextOps,advance_bytes,advanceOps,parentTrace,pc,sp,
    Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    step_mov_reg_mem,step_mov_mem_reg,step_add_operand,compare,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem tick_grants (h : Running c s) (b : Bool) : DataGrants c.auth (tickCode b) s := by
  have ready := h.active.ready
  have inside (w : Bool) : ∀ p, DataByte ⟨w,counter s,8⟩ p → c.frame.area.Contains p := by
    rw [h.regs.counter_eq]
    rintro _ ⟨j,hj,rfl⟩
    have z := space ready.layout
    exact z.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)
  cases b <;> simp only [tickCode,Bool.false_eq_true,if_false,if_true,next_bytes,nextOps,
    advance_bytes,advanceOps] <;>
    refine ⟨⟨[⟨false,counter s,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,
      ⟨[⟨true,counter s,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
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

theorem tick_path {b : Bool} (h : AtIndex c s i (tickAt b)) (live : (tick b s).ms = none) :
    c.Path s (tickEvents b s) (tick b s) := by
  have r := h.running.active.ready
  have data := tick_grants h.running b
  cases b
  · exact Walk.main (fragment_replay (fragments _).nextOK h.pc r.code r.rights data live)
  · exact Walk.main (fragment_replay (fragments _).advanceOK h.pc r.code r.rights data live)

end Crypto.Kzg.QuotientInDomain.X86_64
