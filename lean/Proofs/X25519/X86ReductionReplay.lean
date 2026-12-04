import Proofs.X25519.X86LinearPath
import Proofs.Poly1305.X86AeadMacArgs
import Proofs.X25519.X86ReductionFrame
import Proofs.X25519.X86WorkReady

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte linear Event)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64
  (loadWord load_word_accesses readWord operation_checked operationChecked localAccesses CodeAuthority loaded execute_live_before)
open Crypto.Ed25519.Freeze.X86_64 (fold addOffset select btr63)
open Crypto.Keccak256 (byteLength)

theorem pure_operands {a : Authority} {s : Cpu} {ops : List Instr}
    (pure : ∀ i ∈ ops, ∀ x : Cpu, siteAccesses x i = some []) :
    OperandGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    exact ⟨⟨[], pure i List.mem_cons_self s, fun _ none => nomatch none⟩,
      ih (fun op yes => pure op (List.mem_cons_of_mem _ yes))⟩

private theorem read_local_slot {a : Authority} {sp : Val} (stack : StackGrants a sp)
    (off : Nat) (fits : off + 8 ≤ 512) (p : Val) (read : DataByte (readWord (sp + BitVec.ofNat 64 off)) p) :
    canonical p = true ∧ a.readable p := by
  obtain ⟨j, bound, rfl⟩ := read
  change j < 8 at bound
  have location : sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      (callStackArea sp).base + BitVec.ofNat 64 (80 + off + j) := by
    unfold callStackArea
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [BitVec.sub_add_cancel]
  change canonical (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
    a.readable (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [location]
  have access := stack.both _ (caller_region_contains_offset _ stack.valid (80 + off + j) (by change 80 + off + j < 592; omega))
  exact ⟨access.1, access.2.1⟩

private theorem load_product_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (grants : StackGrants a (s.regs.get .rsp)) : OperandGrants a loadProduct s := by
  have preserve (t : Cpu) (r : GPR) (other : r ≠ .rsp) (off : Val) (awake : t.ms = none) :
      (step (loadWord r .rsp off 8) t).regs.get .rsp = t.regs.get .rsp ∧
        (step (loadWord r .rsp off 8) t).ms = none := by
    rw [load_qword _ _ _ _ _ awake]
    exact ⟨Regs.get_set_ne _ _ _ _ other, awake⟩
  have one (t : Cpu) (r : GPR) (off : Nat) (fits : off + 8 ≤ 512)
      (same : t.regs.get .rsp = s.regs.get .rsp) :
      ∃ data, siteAccesses t (loadWord r .rsp (BitVec.ofNat 64 off) 8) = some data ∧
        ∀ e ∈ data, ∀ p, DataByte e p → canonical p = true ∧
          (if e.write then a.writable p else a.readable p) := by
    refine ⟨_, observed_site (load_word_accesses t r .rsp _ 8), ?_⟩
    intro e seen p byte
    obtain rfl := List.mem_singleton.mp seen
    rw [same] at byte
    exact read_local_slot grants off fits p byte
  let a1 := step (loadWord .r8 .rsp 480 8) s
  let a2 := step (loadWord .r9 .rsp 488 8) a1
  let a3 := step (loadWord .r10 .rsp 496 8) a2
  have first := preserve s .r8 (by decide) 480 live
  have second := preserve a1 .r9 (by decide) 488 first.2
  have third := preserve a2 .r10 (by decide) 496 second.2
  exact ⟨one s .r8 480 (by decide) rfl, one a1 .r9 488 (by decide) first.1,
    one a2 .r10 496 (by decide) (second.1.trans first.1),
    one a3 .r11 504 (by decide) (third.1.trans (second.1.trans first.1)), trivial⟩

private theorem reduction_rules {i : Instr} (part : i ∈ reduction) :
    LinearForm i ∧ ∀ s : Cpu, siteAccesses s i = some [] := by
  simp only [reduction, fold, addOffset, select, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at part
  repeat' rcases part with rfl | part
  all_goals
    refine ⟨?_, fun _ => rfl⟩
    first
    | exact .standard (operation_checked rfl) rfl
    | exact .extra (.dropHigh _)
    | exact .extra (.conditionalMove _ _)

def reducedEvents (s : Cpu) : List Event :=
  straightEvents loadProduct s ++ straightEvents reduction (execute loadProduct s)

set_option maxRecDepth 16384 in
theorem native_reduction {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 901#64) (start : WorkReady base a s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s (reducedEvents s) (reducedOutput s) := by
  let first := execute loadProduct s
  obtain ⟨_, mem, stack, _, cursor, alive⟩ := load_product s start.live
  have loadLinear : loadProduct.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
  have fetchLoad : checkSetup 901 loadProduct = true := by decide +kernel
  have fetchReduce : checkSetup 933 reduction = true := by decide +kernel
  have loadedStart : loaded instructions base first := by
    have h : first.mem = s.mem := mem
    simpa only [Crypto.Poly1305.X86_64.loaded, h] using start.images.top
  have load := run_linear (offset := 901) pc (by decide +kernel) fetchLoad start.images.top start.images.topRights held
    (fun i hit => have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp loadLinear i hit)
      .standard (operation_checked checked.1) checked.2)
    (load_product_grants start.live start.stack) alive
  have reducedPC : first.rip = base + BitVec.ofNat 64 933 := by
    rw [show first.rip = _ from cursor, pc, BitVec.add_assoc]
    rfl
  have reduce := run_linear reducedPC (by decide +kernel) fetchReduce loadedStart start.images.topRights held
    (fun _ hit => (reduction_rules hit).1) (pure_operands (fun _ hit => (reduction_rules hit).2))
    (reduction_effect first alive).2.1
  exact load.append reduce

private theorem public_loads {s t : Cpu} (ops : List Instr)
    (shape : ∀ i ∈ ops, ∃ r off, i = loadWord r .rsp off 8 ∧ r ≠ .rsp)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (aliveS : s.ms = none) (aliveT : t.ms = none) :
    straightEvents ops s = straightEvents ops t ∧ (execute ops s).rip = (execute ops t).rip ∧
      (execute ops s).ms = none ∧ (execute ops t).ms = none := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, pc, aliveS, aliveT⟩
  | cons op tail ih =>
    obtain ⟨r, off, rfl, different⟩ := shape op List.mem_cons_self
    have effectS := load_qword s r .rsp off 8 aliveS
    have effectT := load_qword t r .rsp off 8 aliveT
    have stepSP : (step (loadWord r .rsp off 8) s).regs.get .rsp =
        (step (loadWord r .rsp off 8) t).regs.get .rsp := by
      rw [effectS, effectT, Regs.get_set_ne _ _ _ _ different, Regs.get_set_ne _ _ _ _ different, stack]
    have stepPC : (step (loadWord r .rsp off 8) s).rip = (step (loadWord r .rsp off 8) t).rip := by
      rw [effectS, effectT]
      exact congrArg (· + BitVec.ofNat 64 8) pc
    obtain ⟨events, rip, l, h⟩ := ih (fun i yes => shape i (List.mem_cons_of_mem _ yes))
      stepPC stepSP ((congrArg Cpu.ms effectS).trans aliveS) ((congrArg Cpu.ms effectT).trans aliveT)
    refine ⟨?_, rip, l, h⟩
    simp only [straightEvents, observed_site (load_word_accesses _ _ _ _ _), Option.getD_some, pc, stack, events]

theorem reduction_events_agree {base : Val} {s t : Cpu}
    (pcS : s.rip = base + 901#64) (pcT : t.rip = base + 901#64)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    reducedEvents s = reducedEvents t := by
  have loads : ∀ i ∈ loadProduct, ∃ r off, i = loadWord r .rsp off 8 ∧ r ≠ .rsp := by
    simp only [loadProduct, List.mem_cons, List.not_mem_nil, or_false]
    intro i hit
    rcases hit with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
  obtain ⟨part, pc, lhs, rhs⟩ := public_loads loadProduct loads (pcS.trans pcT.symm) stack liveS liveT
  have final := pure_straight_events pc (reduction_effect _ lhs).2.1 (reduction_effect _ rhs).2.1
    (fun _ hit => (reduction_rules hit).1) (fun _ hit => (reduction_rules hit).2)
  rw [reducedEvents, reducedEvents, part, final]


end Crypto.X25519.Ladder.X86_64
