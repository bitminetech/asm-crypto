import Proofs.BlsFastAggregateVerifyCached.X86Entered
import Proofs.BlsFastAggregateVerifyCached.X86StatusReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)


open Crypto.BlsXmd.X86_64 (rd record record_data Granted)
open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)
open Crypto.Poly1305.X86_64 (move loadWord move_effect load_word_effect lea_word_effect)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

variable {fast : Bool} {base : Val} {ra rb : Authority} {s t : Cpu}

def spillRows (p : Val) : CallSite → List (List Crypto.ARM64.Imported.DataAccess)
  | .validate => [[],[]]
  | .add => [[],[],[]]
  | .core => [[],[rd (p+288#64)],[rd (p+296#64)],[],[rd (p+304#64)]]

theorem arguments_observed (site : CallSite) (s : Cpu) (live : s.ms = none) :
    observations site.arguments s = record s.rip site.arguments (spillRows (s.regs.get .rsp) site) := by
  cases site <;> simp (disch := exact live) only [CallSite.arguments,observations,record,spillRows,
    move_effect,load_word_effect,lea_word_effect]
  all_goals simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses,localAccesses,dataAccesses,operandAccess,move,rd,leaWord,loadWord,fromReg,
    Regs.get_set_ne,Ea.addr,Ea.offset,Size.bytes]

def CallRights (site : CallSite) (r : Authority) (s : Cpu) :=
  ∀ d ∈ (spillRows (s.regs.get .rsp) site).flatten, Granted r d

theorem argument_grants (fast : Bool) (site : CallSite) (r : Authority) (s : Cpu)
    (live : s.ms = none) (access : CallRights site r s) :
    DataGrants r site.arguments s := by
  refine grants_from_events _ _ _ ?_ (checked_supported (arguments_checked fast site))
  intro e member d hit
  rw [arguments_observed _ _ live] at member
  exact access d (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
theorem arguments_paired (site : CallSite) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ps : s.rip = base + BitVec.ofNat 64 site.start) (pt : t.rip = base + BitVec.ofNat 64 site.start)
    (ls : s.ms = none) (lt : t.ms = none)
    (is : loaded (bytes fast) base s) (it : loaded (bytes fast) base t)
    (es : CodeAuthority (bytes fast) base ra) (et : CodeAuthority (bytes fast) base rb)
    (left : CallRights site ra s) (right : CallRights site rb t) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (execute site.arguments s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (execute site.arguments t) ∧
      events.length = site.arguments.length := by
  obtain ⟨a, runS⟩ := wrapper_replay_image (arguments_checked fast site) ps is es (argument_grants fast site ra s ls left)
    (arguments_effect site s ls).live
  obtain ⟨b, runT⟩ := wrapper_replay_image (arguments_checked fast site) pt it et (argument_grants fast site rb t lt right)
    (arguments_effect site t lt).live
  have same : a = b := by
    rw [replay_observes runS, replay_observes runT, arguments_observed site s ls,
      arguments_observed site t lt,ps,pt,stack]
  exact ⟨a, profile_wrapper_linked runS, same.symm ▸ profile_wrapper_linked runT,
    by rw [replay_observes runS, wrapper_observations_length]⟩

def CanInvoke (fast : Bool) (site : CallSite) (r : Authority) (s : Cpu) :=
  let a := execute site.arguments s
  PermittedAccesses r a (site.call fast) (callPush a)

theorem invoke_paired (site : CallSite)
    (ps : s.rip = base + BitVec.ofNat 64 site.start) (pt : t.rip = base + BitVec.ofNat 64 site.start)
    (ls : s.ms = none) (lt : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (is : loaded (bytes fast) base s) (it : loaded (bytes fast) base t)
    (es : CodeAuthority (bytes fast) base ra) (et : CodeAuthority (bytes fast) base rb)
    (left : CallRights site ra s) (right : CallRights site rb t)
    (aa : CanInvoke fast site ra s) (ab : CanInvoke fast site rb t) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (entered fast site s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (entered fast site t) ∧
      events.length = site.arguments.length + 1 := by
  obtain ⟨_, p, q, n⟩ := arguments_paired site stack ps pt ls lt is it es et left right
  have x := arguments_effect site s ls
  have y := arguments_effect site t lt
  have a := call_replay fast site _ (x.at_call ps) (p.keeps_code ⟨es.code, es.separate⟩ is) x.live aa
  have b := call_replay fast site _ (y.at_call pt) (q.keeps_code ⟨et.code, et.separate⟩ it) y.live ab
  have push : callPush (execute site.arguments t) = callPush (execute site.arguments s) := by
    rw [callPush, callPush, x.stack, y.stack, stack]
  rw [x.at_call ps] at a
  rw [y.at_call pt, push] at b
  refine ⟨_, p.append a, q.append b, ?_⟩
  rw [List.length_append, n, List.length_cons, List.length_nil]

#print axioms arguments_observed
#print axioms argument_grants
#print axioms arguments_paired
#print axioms invoke_paired

end Crypto.BlsFastAggregateVerifyCached.X86_64
