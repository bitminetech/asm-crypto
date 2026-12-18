import Proofs.BlsSimpleSwu.X86Dispatch
import Proofs.BlsG1Uncompress.X86Fragments

set_option maxRecDepth 36000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

abbrev checkFragment (adx : Bool) := Crypto.BlsG1Uncompress.X86_64.checkFragmentIn (instructions adx)

theorem arguments_checked (adx : Bool) (site : CallSite) :
    checkFragment adx site.start (site.arguments adx) = true := by
  cases adx <;> cases site <;> decide +kernel

variable {fast : Bool} {base : Val} {ra rb : Authority} {s t : Cpu}

theorem argument_grants (fast : Bool) (site : CallSite) (r : Authority) (s : Cpu) :
    DataGrants r (site.arguments fast) s := by
  cases site <;> simp (config := {decide := true}) [CallSite.arguments, leaWord,
    oneAddress, DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.operandAccess, Crypto.X86_64.dataAccesses]

theorem arguments_public (fast : Bool) (site : CallSite) (s t : Cpu) (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (site.arguments fast) s = observations (site.arguments fast) t := by
  cases site <;> simp (config := {decide := true}) [CallSite.arguments, leaWord,
    oneAddress, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.operandAccess, Crypto.X86_64.dataAccesses, step, Cpu.stopped, ls, lt, Cpu.setReg, Cpu.setRip, pc]

theorem arguments_paired (site : CallSite)
    (ps : s.rip = base + BitVec.ofNat 64 site.start) (pt : t.rip = base + BitVec.ofNat 64 site.start)
    (ls : s.ms = none) (lt : t.ms = none)
    (is : loaded (instructions fast) base s) (it : loaded (instructions fast) base t)
    (es : CodeAuthority (instructions fast) base ra) (et : CodeAuthority (instructions fast) base rb) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (execute (site.arguments fast) s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (execute (site.arguments fast) t) ∧
      events.length = (site.arguments fast).length := by
  obtain ⟨a, runS⟩ := wrapper_replay_image (arguments_checked fast site) ps is es (argument_grants fast site ra s)
    (prepare_effect fast site s ls).live
  obtain ⟨b, runT⟩ := wrapper_replay_image (arguments_checked fast site) pt it et (argument_grants fast site rb t)
    (prepare_effect fast site t lt).live
  have same : a = b := by
    rw [replay_observes runS, replay_observes runT, arguments_public fast site s t (ps.trans pt.symm) ls lt]
  exact ⟨a, profile_wrapper_linked runS, same.symm ▸ profile_wrapper_linked runT,
    by rw [replay_observes runS, wrapper_observations_length]⟩

def entered (fast : Bool) (site : CallSite) (s : Cpu) :=
  step (site.call fast) (execute (site.arguments fast) s)

theorem Prepared.at_call {site : CallSite} (h : Prepared fast site s t)
    (pc : s.rip = base + BitVec.ofNat 64 site.start) : t.rip = base + BitVec.ofNat 64 site.offset := by
  have fit : site.start + (site.offset - site.start) = site.offset := by cases fast <;> cases site <;> decide
  rw [h.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, fit]

def CanInvoke (fast : Bool) (site : CallSite) (r : Authority) (s : Cpu) :=
  let a := execute (site.arguments fast) s
  PermittedAccesses r a (site.call fast) (callPush a)

theorem invoke_paired (site : CallSite)
    (ps : s.rip = base + BitVec.ofNat 64 site.start) (pt : t.rip = base + BitVec.ofNat 64 site.start)
    (ls : s.ms = none) (lt : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (is : loaded (instructions fast) base s) (it : loaded (instructions fast) base t)
    (es : CodeAuthority (instructions fast) base ra) (et : CodeAuthority (instructions fast) base rb)
    (aa : CanInvoke fast site ra s) (ab : CanInvoke fast site rb t) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (entered fast site s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (entered fast site t) ∧
      events.length ≤ 4 := by
  obtain ⟨_, p, q, n⟩ := arguments_paired site ps pt ls lt is it es et
  have x := prepare_effect fast site s ls
  have y := prepare_effect fast site t lt
  have a := call_replay fast site _ (x.at_call ps) (p.keeps_code ⟨es.code, es.separate⟩ is) x.live aa
  have b := call_replay fast site _ (y.at_call pt) (q.keeps_code ⟨et.code, et.separate⟩ it) y.live ab
  have push : callPush (execute (site.arguments fast) t) = callPush (execute (site.arguments fast) s) := by
    rw [callPush, callPush, x.stack, y.stack, stack]
  rw [x.at_call ps] at a
  rw [y.at_call pt, push] at b
  refine ⟨_, p.append a, q.append b, ?_⟩
  rw [List.length_append, n, List.length_cons, List.length_nil]
  cases fast <;> cases site <;> decide

#print axioms arguments_checked
#print axioms argument_grants
#print axioms arguments_public
#print axioms arguments_paired
#print axioms Prepared.at_call
#print axioms invoke_paired

end Crypto.BlsSimpleSwu.X86_64
