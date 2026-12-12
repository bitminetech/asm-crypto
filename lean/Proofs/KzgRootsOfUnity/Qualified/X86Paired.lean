import Proofs.KzgRootsOfUnity.Qualified.X86PreludeTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.FrPow.X86_64 (status_effect status_facts statusZero cleared)
open Crypto.Kzg.FrPow (ExponentWords)

theorem conversion_paired {base : Val} {s t u v x y : Cpu} {order : Nat}
    {a : ScopedInvocation base s order} {b : ScopedInvocation base t order}
    (p : Prepared a u) (q : Prepared b v)
    (c : Converted base a.authority s u x) (d : Converted base b.authority t v y)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events, LinkedReplay base a.authority u events x ∧ LinkedReplay base b.authority v events y := by
  obtain ⟨left, m, n, o, rfl, lp, lr⟩ := c.nativeTrace
  obtain ⟨right, i, j, k, rfl, rp, rr⟩ := d.nativeTrace
  have sp := p.arguments.stack.trans ((congrArg (fun p => p - 120#64 - 8#64) stack).trans q.arguments.stack.symm)
  have same : Crypto.Kzg.FrFromU64.X86_64.SamePublic left right :=
    ⟨sp, p.arguments.output.trans (dest.trans q.arguments.output.symm),
      p.arguments.input.trans q.arguments.input.symm, p.arguments.link.trans q.arguments.link.symm⟩
  rw [← Crypto.Kzg.FrFromU64.X86_64.public_trace same lp rp] at rr
  exact ⟨_, lr, rr⟩

theorem power_edge_public {s t : Cpu} (pos : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    publicEvents powerCall s = publicEvents powerCall t := by
  have a := power_args s liveS
  have b := power_args t liveT
  have liveA : (execute preparePower s).ms = none := by rw [a]; exact liveS
  have liveB : (execute preparePower t).ms = none := by rw [b]; exact liveT
  have args : publicEvents preparePower s = publicEvents preparePower t := by
    apply pure_observe _ (by decide) pos liveA liveB
    intro i member u
    simp only [preparePower, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  have atCall : (execute preparePower s).rip = (execute preparePower t).rip := by rw [a, b, pos]
  have sp : (execute preparePower s).regs.get .rsp = (execute preparePower t).regs.get .rsp := by
    rw [a, b]
    simpa (config := {decide := true}) [Regs.get_set_ne] using stack
  unfold powerCall
  rw [publicEvents_append, publicEvents_append, args, call_events _ _ atCall sp]

theorem power_events_public {base : Val} {s t u v : Cpu} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    {left right : List Event}
    (pathA : LinkedReplay base a.authority s left u) (pathB : LinkedReplay base b.authority t right v)
    (argsA : PowerArgs s u base) (argsB : PowerArgs t v base)
    (linkA : u.mem.readSize .q (u.regs.get .rsp) = base + 0x76#64)
    (linkB : v.mem.readSize .q (v.regs.get .rsp) = base + 0x76#64)
    (wordsA : ∀ i : Fin 4, u.mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) =
      (ExponentWords.ofNat (exponent order)).word i.val)
    (wordsB : ∀ i : Fin 4, v.mem.readSize .q (locals t + BitVec.ofNat 64 (8 * i.val)) =
      (ExponentWords.ofNat (exponent order)).word i.val)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : s.regs.get .rsi = t.regs.get .rsi) :
    Crypto.Kzg.FrPow.X86_64.serialEvents u = Crypto.Kzg.FrPow.X86_64.serialEvents v := by
  obtain ⟨p, rfl, _⟩ := power_invocation a pathA argsA
  obtain ⟨q, rfl, _⟩ := power_invocation b pathB argsB
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  have eA := point_exponent argsA wordsA
  have eB := point_exponent argsB wordsB
  have exponent : Crypto.Kzg.FrPow.X86_64.exponentAt p.cpu = Crypto.Kzg.FrPow.X86_64.exponentAt q.cpu := by
    unfold Crypto.Kzg.FrPow.X86_64.exponentAt
    apply congrArg ExponentWords.ofNat
    exact eA.trans eB.symm
  exact Crypto.Kzg.FrPow.X86_64.trace_public
    ⟨argsA.stack.trans ((congrArg (fun p => p - 120#64 - 8#64) stack).trans argsB.stack.symm),
      argsA.input.trans (dest.trans argsB.input.symm), argsA.expPtr.trans (localSP.trans argsB.expPtr.symm),
      argsA.output.trans ((congrArg (· + 32#64) localSP).trans argsB.output.symm),
      exponent, linkA.trans linkB.symm⟩

theorem finish_events_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : publicEvents exit s = publicEvents exit t := by
  rw [publicEvents_regular (by decide), publicEvents_regular (by decide)]
  have fs := status_facts s ls
  have ft := status_facts t lt
  have nextPC : (cleared s).rip = (cleared t).rip := by
    rw [status_effect _ ls, status_effect _ lt]
    change s.rip + 2#64 = t.rip + 2#64
    rw [pc]
  have sameSP := fs.2.1.trans (sp.trans ft.2.1.symm)
  have tail := Crypto.Kzg.FrPow.X86_64.return_public 72#64 fs.1 ft.1 nextPC sameSP
  change (s.rip, statusZero, []) :: Crypto.X25519.Mul.X86_64.publicEvents (returnCode 72#64 4) (cleared s) =
    (t.rip, statusZero, []) :: Crypto.X25519.Mul.X86_64.publicEvents (returnCode 72#64 4) (cleared t)
  rw [pc, tail]

theorem paired_replay {base : Val} {s t : Cpu} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ u v events, LinkedReplay base a.authority s events u ∧ LinkedReplay base b.authority t events v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨_, prepA⟩ := prepare_exponent a lo hi
  obtain ⟨_, prepB⟩ := prepare_exponent b lo hi
  have prepStepB := prepB.canonicalTrace
  rw [← preparation_public a b lo hi stack input] at prepStepB
  obtain ⟨_, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, convA, convB⟩ := conversion_paired prepA prepB convertedA convertedB stack dest
  obtain ⟨_, argsA, linkA, tableA, sizeA, wordsA, childMemA, ⟨_, budgetA, pathA⟩, edgeA⟩ :=
    enter_power a prepA convertedA
  obtain ⟨_, argsB, linkB, tableB, sizeB, wordsB, childMemB, ⟨_, budgetB, pathB⟩, edgeB⟩ :=
    enter_power b prepB convertedB
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)
    (convertedA.sp.trans (localSP.trans convertedB.sp.symm)) convertedA.live convertedB.live] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB linkA linkB wordsA wordsB stack dest
  obtain ⟨_, valueA⟩ := run_power a pathA argsA linkA tableA sizeA wordsA
  obtain ⟨_, valueB⟩ := run_power b pathB argsB linkB tableB sizeB wordsB
  have powA := valueA.canonicalTrace
  have powB := valueB.canonicalTrace
  obtain ⟨_, pA, runA⟩ := valueA.trace
  obtain ⟨_, pB, runB⟩ := valueB.trace
  obtain ⟨_, firstA, visitA⟩ := first_value_segment a (by rw [List.length_append]; omega) (pathA.append runA) valueA two
  obtain ⟨_, firstB, visitB⟩ := first_value_segment b (by rw [List.length_append]; omega) (pathB.append runB) valueB two
  rw [← roots] at powB
  have table := valueA.table.trans (dest.trans valueB.table.symm)
  rw [← first_events_public valueA.pc valueB.pc valueA.live valueB.live table] at visitB
  have initialA := firstA.loop_start (first_saved a two prepA convertedA valueA firstA childMemA)
  have initialB := firstB.loop_start (first_saved b two prepB convertedB valueB firstB childMemB)
  obtain ⟨_, _, _, loopA, loopB, endA, endB⟩ :=
    paired_loop initialA initialB stack dest (by decide) (by omega) fits
  obtain ⟨_, _, retA⟩ := finish_segment a endA
  obtain ⟨_, _, retB⟩ := finish_segment b endB
  rw [← finish_events_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm)) endA.live endB.live] at retB
  exact ⟨_, _, _, (((((prepA.canonicalTrace.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((prepStepB.append convB).append edgeB).append powB).append visitB).append loopB).append retB⟩

theorem scheduled_replay {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (env : Environment (scope base s order)) {events : List Event}
    (path : LinkedReplay base c.borrowed.authority s events t) :
    ∃ out, LinkedSchedule base c.authority env 0 s events out ∧
      ∀ e ∈ events, CallAccess (scope base s order) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, actual, _⟩ := path.scheduled env c.borrowed.permissions
    (fun r j h => .inl (c.wrapper_shared r j h)) (fun j h => .inl (c.multiply_shared j h)) 0 s.mem (KeepsBorrowed.refl _ _)
  have entry : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  have native : LinkedSchedule base c.authority env 0 s events {t with mem := m} :=
    Eq.mp (congrArg (fun q : Cpu => LinkedSchedule base c.authority env 0 q events {t with mem := m}) entry)
      (LinkedSchedule.widen actual)
  exact ⟨_, native, path.borrowed_accesses c.borrowed.permissions⟩

theorem verified_paired {base : Val} {s t : Cpu} {order : Nat} (a : Invocation base s order)
    (b : Invocation base t order) (envA : Environment (scope base s order)) (envB : Environment (scope base t order))
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ u v events, LinkedSchedule base a.authority envA 0 s events u ∧
      LinkedSchedule base b.authority envB 0 t events v := by
  obtain ⟨_, _, _, left, right⟩ := paired_replay a.borrowed b.borrowed stack input dest
  obtain ⟨u, left, _⟩ := scheduled_replay a envA left
  obtain ⟨v, right, _⟩ := scheduled_replay b envB right
  exact ⟨u, v, _, left, right⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
