import Proofs.BlsSkToPk.RISCVChildRun

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
variable {base : Addr} {s t u : CPU}
open Crypto.BlsG1Compress.RISCV64 (Caller scope point clip SerialPath AmbientResult)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
local notation "BCFrame" => Crypto.BlsG1Compress.RISCV64.frame
local notation "BCOut" => Crypto.BlsG1Compress.RISCV64.output
local notation "BCEvents" => Crypto.BlsG1Compress.RISCV64.Events

open Crypto.BlsG1Mul.Standard.RISCV64 (traceCount)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)

def headBound := traceCount + BlsG1Compress.RISCV64.instructionBound + 268
def instructionBound := headBound + 16

theorem Frame.trans {v : CPU} (a : Frame s t u) (b : Frame s u v) : Frame s t v :=
  fun p hit no => (b p hit no).trans (a p hit no)

theorem Rights.append {e f} (a : Rights s e) (b : Rights s f) : Rights s (e ++ f) :=
  fun i hi => (List.mem_append.mp hi).elim (a i) (b i)

variable {c : Call base} {env : c.Environment} {m : Machine} {e : Events}

def FrontPath (env : c.Environment) (e : Events) (m : Machine) (t : CPU) :=
  SailRun env.schedule 0 env.machine c.cpu e m t ∨
  ∃ n u a b, SailRun env.schedule 0 env.machine c.cpu a n u ∧
    Compression c.entry env.schedule a.length n u b m t ∧ e = a ++ b

def Execution (c : Call base) (env : c.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ a b m t n, FrontPath env a m t ∧ SailRun env.schedule a.length m t b n out ∧
    StateAgrees n out ∧ SystemRegistersAgree env.machine n ∧ events = a ++ b

structure Front (env : c.Environment) (e : Events) (m : Machine) (t : CPU) : Prop where
  path : FrontPath env e m t
  live : Running c.entry t m
  sys : SystemRegistersAgree env.machine m
  bound : e.length ≤ headBound
  rights : Rights c.entry e
  site : ReturnSite c.entry t
  value : Value c.entry t
  failure : status (key c.entry) ≠ 0#64 → ∀ p, (output c.entry).Contains p → t.mem.cells p = c.cpu.mem.cells p
  frame : Frame c.entry c.cpu t
  gp : t.reg 3#5 = c.cpu.reg 3#5
  tp : t.reg 4#5 = c.cpu.reg 4#5

structure Result (c : Call base) (out : CPU) : Prop where
  status : out.reg 10#5 = BlsSkToPk.status (key c.cpu)
  value : Value c.cpu out
  failure : BlsSkToPk.status (key c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : Frame c.cpu c.cpu out
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5

theorem entry_key (c : Call base) : key c.entry = key c.cpu := by
  apply digest_on _ c.resources.start.parser.valid
  exact fun _ _ => restricted_read8 _ _ _

theorem entry_view (c : Call base) : c.entry = view (scopeAt c.entry) c.cpu := by rw [entry_scope];rfl

theorem initial (env : c.Environment) : Running c.entry c.cpu env.machine :=
  ⟨env.code,env.board,env.initial⟩

theorem output_limbs (m n : Crypto.RISCV64.Memory) (p : Addr)
    (cells : ∀ i < 48, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    readLimbs m p = readLimbs n p := by
  have each (off : Nat) (fits : off + 8 ≤ 48) : m.read64 (p + BitVec.ofNat 64 off) = n.read64 (p + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells (off + i.val) (by have := i.isLt; omega)
  simp only [readLimbs]
  have first := each 0 (by omega)
  simp only [BitVec.add_zero] at first
  rw [first, each 8 (by omega), each 16 (by omega), each 24 (by omega), each 32 (by omega), each 40 (by omega)]

theorem finish (h : Front env e m t) :
    let f := suffixTrace c.entry (view (scopeAt c.entry) t)
    ∃ out, Execution c env (e ++ f) out ∧ (e ++ f).length ≤ instructionBound ∧
      Result c out ∧ Rights c.cpu (e ++ f) := by
  have r : Resources c.entry := c.resources
  obtain ⟨code,grant⟩ := h.live.code.clipped r
  obtain ⟨u,path,rest,mem,ret⟩ := exit_replay r (h.site.clipped r) code grant
  obtain ⟨n,out,seg,v⟩ := advance r h.live env.schedule e.length rfl path
  have cells (p) (hit : (output c.entry).Contains p) : out.mem.cells p = t.mem.cells p := by
    rw [← v.owned p (.inr hit),mem]
    exact owned (scopeAt c.entry) t.mem p (.inr hit)
  have value : Value c.entry out := by
    intro bytes eq
    refine Eq.trans ?_ (h.value bytes eq)
    have same := output_limbs out.mem t.mem (c.entry.reg 11#5)
      (fun i hi => cells _ (caller_region_contains_offset _ r.out.extent i hi))
    rw [same]
  refine ⟨out,⟨e,_,m,t,n,h.path,seg.path,seg.running.agree,h.sys.trans seg.system,rfl⟩,?_,
    ⟨(v.reg _).symm.trans (ret.trans (congrArg status (entry_key c))),?_,?_,?_,
      v.pc.symm.trans rest.returns,(v.reg _).symm.trans rest.stack,
      fun i => (v.reg _).symm.trans (rest.saved i),seg.gp.trans h.gp,seg.tp.trans h.tp⟩,?_⟩
  · dsimp only
    rw [List.length_append]
    exact Nat.add_le_add h.bound (suffix_length _ _)
  · unfold Value at value ⊢
    rw [entry_key] at value
    exact value
  · intro bad p hit
    exact (cells p hit).trans (h.failure (by rw [entry_key];exact bad) p hit)
  · have f := h.frame.trans seg.frame
    unfold Frame at f
    rw [entry_scope] at f
    exact f
  · have rights := h.rights.append seg.rights
    unfold Rights at rights
    rw [entry_scope] at rights
    exact rights

end Crypto.BlsSkToPk.RISCV64
