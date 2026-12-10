import Proofs.Ed25519ScalarReduce.X86PublicTail
import Proofs.Ed25519ScalarReduce.X86PublicSum

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

private theorem Site.public_event (site : Site) {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    site.event s = site.event t := by
  rw [Site.event, Site.event, pc, stack]

theorem whole_events_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    wholeEvents base a.cpu = wholeEvents base b.cpu := by
  obtain ⟨_, _, av⟩ := a.sum_words
  obtain ⟨_, _, bv⟩ := b.sum_words
  let ab := a.sum_bounds av
  let bb := b.sum_bounds bv
  obtain ⟨_, _, al⟩ := a.lower_run
  obtain ⟨_, _, bl⟩ := b.lower_run
  obtain ⟨_, _, ah⟩ := a.upper_run
  obtain ⟨_, _, bh⟩ := b.upper_run
  obtain ⟨_, asum⟩ := a.sum_run ab
  obtain ⟨_, bsum⟩ := b.sum_run bb
  obtain ⟨_, _, af⟩ := a.final_run ab
  obtain ⟨_, _, bf⟩ := b.final_run bb
  have ua := al.upper_arguments
  have ub := bl.upper_arguments
  have za := ah.sum_arguments
  have zb := bh.sum_arguments
  have fa := asum.final_arguments
  have fb := bsum.final_arguments
  have lowLink := Site.lowerProduct.public_event (a.first_arguments.1.trans b.first_arguments.1.symm)
    (a.first_arguments.2.1.trans (same.snapshot.trans b.first_arguments.2.1.symm))
  have upperLink := Site.upperProduct.public_event (ua.cursor.trans ub.cursor.symm)
    (ua.stack.trans (same.snapshot.trans ub.stack.symm))
  have sumLink := Site.sum.public_event (za.cursor.trans zb.cursor.symm)
    (za.stack.trans (same.snapshot.trans zb.stack.symm))
  have finalLink := Site.standardProduct.public_event (fa.cursor.trans fb.cursor.symm)
    (fa.stack.trans (same.snapshot.trans fb.stack.symm))
  have upperSetup := upper_arguments_public (al.pc.trans bl.pc.symm) al.live bl.live
  have sumSetup := sum_arguments_public (ah.pc.trans bh.pc.symm) ah.live bh.live
  have finalSetup := final_arguments_public (asum.pc.trans bsum.pc.symm)
    (asum.stack.trans (same.snapshot.trans bsum.stack.symm)) asum.live bsum.live
  have tail := release_public (af.pc.trans bf.pc.symm) (af.stack.trans (same.snapshot.trans bf.stack.symm))
    af.live bf.live
  rw [wholeEvents, wholeEvents, prefix_public a b same, lowLink, lower_product_public a b same,
    upperSetup, upperLink, upper_product_public a b same, sumSetup, sumLink, sum_public a b same ab bb,
    finalSetup, finalLink, final_product_public a b same ab bb, tail]

theorem Invocation.scheduled_observed {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ out, LinkedSchedule (family base) call.authority env 0 call.cpu (wholeEvents base call.cpu) out ∧
      Result call out ∧
      ∀ e ∈ wholeEvents base call.cpu, CallAccess (scopeAt base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨_, _, numeric⟩ := call.sum_words
  obtain ⟨_, _, body⟩ := call.final_run (call.sum_bounds numeric)
  obtain ⟨_, ret⟩ := body.return_run
  have path := call.whole_observed
  obtain ⟨m, run, agreement⟩ := path.scheduled env call.permissions call.code_protected 0 call.cpu.mem
    (KeepsBorrowed.refl _ _)
  have ordinary : ({call.cpu with mem := call.cpu.mem} : Cpu) = call.cpu := by cases call.cpu; rfl
  rw [ordinary] at run
  exact ⟨_, run, result_from_schedule call numeric body ret m agreement, path.borrowed_accesses call.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := code.length + 3 * ScalarMul.X86_64.code.length + Crypto.Ed25519.ScalarAdd.X86_64.code.length
  scheduled := fun {base} call env events out =>
    LinkedSchedule (family base) call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule (family base) call.authority env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace ed25519_scalar_reduce

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun run => run.1)
  · intro base call env
    obtain ⟨out, run, semantic, borrowed⟩ := call.scheduled_observed env
    exact ⟨out, wholeEvents base call.cpu, run, (whole_event_length base call.cpu).le, semantic,
      fun e he access ha => (List.mem_singleton.mp ha).symm ▸ borrowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := a.scheduled_observed envA
    obtain ⟨outB, runB, _, _⟩ := b.scheduled_observed envB
    rw [← whole_events_public a b same] at runB
    exact ⟨outA, outB, wholeEvents base a.cpu, (wholeEvents base a.cpu).length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end ed25519_scalar_reduce

#print axioms ed25519_scalar_reduce.equal

end Crypto.Ed25519.ScalarReduce.X86_64
