import Proofs.KzgShiftVals.X86Finish
import Proofs.X25519Mul.X86Public

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.Kzg.FrMul.X86_64 (Inputs PublicPointers public_trace)

private def agreesWithScalar (i : Instr) : Bool :=
  match i.op with
  | .un .neg .q (.reg .rax false) => false
  | _ => true

private theorem accesses_scalar (s : Cpu) (i : Instr) (h : agreesWithScalar i = true) :
    Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.Poly1305.X86_64.localAccesses s i := by
  unfold agreesWithScalar at h
  unfold Crypto.BlsFpNeg.X86_64.localAccesses
  split at h <;> simp_all

theorem scalar_events (ops : List Instr) (s : Cpu) (check : ops.all agreesWithScalar = true) :
    wrapperEvents ops s = publicEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at check
    simp only [wrapperEvents, publicEvents, accesses_scalar s i check.1, ih _ check.2]

theorem test_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    wrapperEvents testIndex s = wrapperEvents testIndex t := by
  let cmp := Crypto.KzgBitReversal.X86_64.compare .r13 .rbp
  let branch : Instr := ⟨.jcc .ae 102#64, 2⟩
  change [(s.rip, cmp, []), ((step cmp s).rip, branch, [])] =
    [(t.rip, cmp, []), ((step cmp t).rip, branch, [])]
  rw [show step cmp s = _ from Crypto.KzgBitReversal.X86_64.compare_effect s .r13 .rbp liveS,
    show step cmp t = _ from Crypto.KzgBitReversal.X86_64.compare_effect t .r13 .rbp liveT]
  simp only [pc]

theorem latch_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    wrapperEvents nextIndex s = wrapperEvents nextIndex t := by
  let add : Instr := ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩
  let jump : Instr := ⟨.jmp (.rel (-107#64)), 2⟩
  change [(s.rip, add, []), ((step add s).rip, jump, [])] =
    [(t.rip, add, []), ((step add t).rip, jump, [])]
  have placed (u : Cpu) (live : u.ms = none) : (step add u).rip = u.rip + 4#64 := by
    dsimp only [add]
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
    rfl
  rw [placed s liveS, placed t liveT, pc]

theorem value_arguments_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    valueEvents s = valueEvents t := by
  have one (u : Cpu) (live : u.ms = none) :
      (scaledPrefix u).rip = u.rip + 3#64 ∧ (scaledPrefix u).ms = none :=
    ⟨congrArg Cpu.rip (move_effect u .rdi .r13 live), (congrArg Cpu.ms (move_effect u .rdi .r13 live)).trans live⟩
  have first := one s liveS
  have second := one t liveT
  let a := step scaleIndex (scaledPrefix s)
  let b := step scaleIndex (scaledPrefix t)
  have aPC : a.rip = (scaledPrefix s).rip + 4#64 := congrArg Cpu.rip (shift_effect _ first.2)
  have bPC : b.rip = (scaledPrefix t).rip + 4#64 := congrArg Cpu.rip (shift_effect _ second.2)
  have shared : a.rip = b.rip := by rw [aPC, bPC, first.1, second.1, pc]
  have tail :
      wrapperEvents valueTail a = wrapperEvents valueTail b := by
    rw [scalar_events valueTail a (by decide +kernel), scalar_events valueTail b (by decide +kernel)]
    apply pure_observe _ (by decide +kernel) shared (value_fields s liveS).live (value_fields t liveT).live
    intro i member u
    change i ∈ [addArray, ⟨.lea .q .rsi {base := some .rsp}, 4⟩,
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  change ([(s.rip, move .rdi .r13, [])] ++ [((scaledPrefix s).rip, scaleIndex, [])]) ++
      wrapperEvents valueTail a = _
  rw [show valueEvents t =
    ([(t.rip, move .rdi .r13, [])] ++ [((scaledPrefix t).rip, scaleIndex, [])]) ++
      wrapperEvents valueTail b from rfl, pc, first.1, second.1, pc, tail]

theorem power_arguments_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    wrapperEvents powerOperands s = wrapperEvents powerOperands t := by
  rw [scalar_events powerOperands s (by decide +kernel), scalar_events powerOperands t (by decide +kernel)]
  apply pure_observe _ (by decide +kernel) pc (power_fields s liveS).live (power_fields t liveT).live
  intro i member u
  simp only [powerOperands, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> rfl

theorem call_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : site.callEvents s = site.callEvents t := by
  have start : site.argEvents s = site.argEvents t := by
    cases site
    · exact value_arguments_public pc liveS liveT
    · exact power_arguments_public pc liveS liveT
  obtain ⟨widthS, a, rightS⟩ := site.arguments s liveS
  obtain ⟨widthT, b, rightT⟩ := site.arguments t liveT
  have width : widthS = widthT := by omega
  rw [Site.callEvents, Site.callEvents, start, a.rip, b.rip, pc, width, a.stack, b.stack, stack]

theorem child_public (site : Site) {base : Val} {s t : Cpu}
    (pcS : s.rip = base + BitVec.ofNat 64 site.start) (pcT : t.rip = base + BitVec.ofNat 64 site.start)
    (liveS : s.ms = none) (liveT : t.ms = none) (target : canonical (multiplyBase base) = true)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : site.dest s = site.dest t) (right : site.right s = site.right t)
    (inputsS : Inputs (site.called s) (multiplyBase base)) (inputsT : Inputs (site.called t) (multiplyBase base)) :
    site.childEvents s = site.childEvents t := by
  obtain ⟨_, a, _⟩ := site.arguments s liveS
  obtain ⟨_, b, _⟩ := site.arguments t liveT
  have same : PublicPointers (site.called s) (site.called t) := by
    rw [site.call_state pcS liveS target, site.call_state pcT liveT target]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [stack]
    · simp [Regs.get_set_ne, a.destination, b.destination, stack]
    · simp [Regs.get_set_ne, a.left, b.left, dest]
    · simp [Regs.get_set_ne, a.right, b.right, right]
  rw [Site.childEvents, Site.childEvents, call_public site (pcS.trans pcT.symm) liveS liveT stack, public_trace inputsS inputsT same]

theorem address_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    addressEvents s = addressEvents t := by
  have one (u : Cpu) (live : u.ms = none) :
      (scaledPrefix u).rip = u.rip + 3#64 ∧ (scaledPrefix u).ms = none :=
    ⟨congrArg Cpu.rip (move_effect u .rdi .r13 live), (congrArg Cpu.ms (move_effect u .rdi .r13 live)).trans live⟩
  have a := one s liveS
  have b := one t liveT
  have p := congrArg Cpu.rip (shift_effect (scaledPrefix s) a.2)
  have q := congrArg Cpu.rip (shift_effect (scaledPrefix t) b.2)
  change (step scaleIndex (scaledPrefix s)).rip = _ at p
  change (step scaleIndex (scaledPrefix t)).rip = _ at q
  change [(s.rip, _, []), ((scaledPrefix s).rip, _, []), ((step scaleIndex (scaledPrefix s)).rip, _, [])] =
    [(t.rip, _, []), ((scaledPrefix t).rip, _, []), ((step scaleIndex (scaledPrefix t)).rip, _, [])]
  rw [p, q, a.1, b.1, pc]

theorem copied_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (dst : site.dest s = site.dest t) :
    site.copyEvents s = site.copyEvents t := by
  cases site
  · obtain ⟨sr, spc, _, _⟩ := address_fields s liveS
    obtain ⟨tr, tpc, _, _⟩ := address_fields t liveT
    have tail := pairs_public .rdi 4 (s := addressed s) (t := addressed t)
      (spc.trans ((congrArg (· + 10#64) pc).trans tpc.symm))
      (by rw [sr, tr, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp), sp])
      (by rw [sr, tr, Regs.get_set_same, Regs.get_set_same]; exact dst)
    exact congrArg₂ List.append (address_public pc liveS liveT) tail
  · exact pairs_public .rsp 5 pc sp sp

theorem multiply_public (site : Site) {base : Val} {s t : Cpu} {a b a' b' : EthLib.Cryptography.Bls.Fr}
    {spillS linkS tmpS spillT linkT tmpT : Region}
    (pcS : s.rip = base + BitVec.ofNat 64 site.start) (pcT : t.rip = base + BitVec.ofNat 64 site.start)
    (liveS : s.ms = none) (liveT : t.ms = none) (target : canonical (multiplyBase base) = true)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : site.dest s = site.dest t) (right : site.right s = site.right t)
    (left : Effect site base spillS linkS tmpS s (site.result s) a b)
    (other : Effect site base spillT linkT tmpT t (site.result t) a' b') :
    site.events s = site.events t := by
  have front := child_public site pcS pcT liveS liveT target stack dest right left.inputs other.inputs
  have tailTarget (u : Cpu) (v : Cpu) (sp : v.regs.get .rsp = u.regs.get .rsp)
      (regs : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), v.regs.get r = u.regs.get r) :
      site.dest v = site.dest u := by
    cases site
    · unfold Site.dest
      rw [regs .r13 (by decide), regs .rbx (by decide)]
    · exact sp
  have dstS := tailTarget s (site.childResult s) left.child.stack left.child.keep
  have dstT := tailTarget t (site.childResult t) other.child.stack other.child.keep
  have tail := copied_public site (left.child.pc.trans other.child.pc.symm) left.child.live other.child.live
    (left.child.stack.trans (stack.trans other.child.stack.symm)) (dstS.trans (dest.trans dstT.symm))
  exact congrArg₂ List.append front tail

end Crypto.Kzg.ShiftVals.X86_64
