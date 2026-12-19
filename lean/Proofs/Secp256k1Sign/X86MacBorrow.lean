import Proofs.Secp256k1Sign.X86MacCore
import Proofs.HMACSHA256.X86EntryProfileSchedule

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256.X86_64
open Crypto.Baseline (BorrowScope CallAccess)
open X86 Crypto.X86_64
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem MacResources.covered {fast os base sp s a scope} (g : MacResources fast os base sp s a)
    (permissions : ScopedAuthority scope a) :
    NestedScope (profileEntryScope fast os base s 56 128 200) scope := by
  have l : MacLayout sp (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)
      (s.regs.get .rdx) (s.regs.get .rcx) 8 (profileEntryFrameBytes fast) :=
    mac_layout g.ptr.lower g.ptr.upper g.align (by decide) (by cases fast <;> decide)
      (by simpa using g.ptr.stack) g.key g.msg g.ptr.scratch g.ptr.tag
  have cell (p) (h : MacCell sp p) : scope.exclusive p := by
    exact permissions.write p (g.range p h).2.1
  have owned (p) (h : (profileEntryScope fast os base s 56 128 200).exclusive p) : scope.exclusive p := by
    apply cell
    rcases h with work | buf | tag
    · exact l.stackRange p work
    · exact l.scratchRange p buf
    · exact l.macRange p tag
  refine ⟨?_,owned⟩
  intro p h
  rcases h with (code | key | msg | ret) | work
  · exact permissions.exec p (g.execute p code)
  · exact .inr (cell p (l.keyRange p key))
  · exact .inr (cell p (l.messageRange p msg))
  · exact .inr (cell p (l.returnRange p ret))
  · exact .inr (owned p work)

open Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.KeyProfile (System)

/-- Schedule the exact serial HMAC path with the signer's original authority. -/
def DigestScheduled (fast : Bool) (os : System) (base : Val) (kn capacity : Nat)
    (authority : Authority) {scope : BorrowScope} (env : Environment scope)
    (tick : Nat) (actual : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  LinkedSchedule base authority env tick actual trace out ∨
  ∃ called start postKey invoke actualFinish afterFinish front normalize middle finishEvents tail,
    LinkedSchedule base authority env tick actual front start ∧
    EntryKeyScheduled fast os (routineAddress base key) called kn authority env
      (tick + front.length) start normalize postKey ∧
    LinkedSchedule base authority env (tick + front.length + normalize.length) postKey middle actualFinish ∧
    EntryFinishScheduled fast os (routineAddress base Crypto.HMACSHA256.X86_64.finish) invoke (capacity - 8) authority env
      (tick + front.length + normalize.length + middle.length) actualFinish finishEvents afterFinish ∧
    LinkedSchedule base authority env
      (tick + front.length + normalize.length + middle.length + finishEvents.length) afterFinish tail out ∧
    trace = front ++ normalize ++ middle ++ finishEvents ++ tail

theorem digest_scheduled {fast os base s input message kn capacity authority scope inner serial}
    (path : ProfileEntrySerial fast os base authority s input message kn capacity inner serial)
    (covered : NestedScope inner scope) (rights : ScopedAuthority scope authority)
    (env : Environment scope) (tick : Nat) (initial : Mem)
    (keptInitial : KeepsBorrowed scope s.mem.read initial.read) :
    ∃ mem trace,
      DigestScheduled fast os base kn capacity authority env tick {s with mem := initial} trace {serial with mem := mem} ∧
      EntryTrace fast os base s input message kn capacity authority trace ∧
      (∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      KeepsBorrowed scope serial.mem.read mem.read ∧ FinishSHAPlatform serial = FinishSHAPlatform s := by
  cases path with
  | short small _ _ run =>
    have owned e h := run.borrowed_accesses rights e h
    obtain ⟨mem, steps, kept⟩ := run.schedule env owned tick initial keptInitial
    exact ⟨_, _, .inl steps, .short small, owned, kept, platformSame run.platform⟩
  | @full _ called _ _ _ _ _ invoke _ _ keyTrace room _ _ keyPath keyArgs keyScope _ _ _ _ _
      finishRan finishCaller finishArgs finishScope _ _ frontSteps innerSteps returnSteps =>
    obtain ⟨after, body, finishLocal, _⟩ := finishRan
    have preOwned e h := frontSteps.borrowed_accesses rights e h
    have copyOwned e h := innerSteps.borrowed_accesses rights e h
    have retOwned e h := returnSteps.borrowed_accesses rights e h
    let kTick := tick + (entryBefore base s capacity).length
    let cTick := kTick + keyTrace.length
    let fTick := cTick + (entryBetween base s message).length
    obtain ⟨start, pre, keptPre⟩ := frontSteps.schedule env preOwned tick initial keptInitial
    obtain ⟨postKey, normalized, keptKey, keyOwned, keyStable⟩ := keyPath.schedule (keyScope.trans covered) env kTick start keptPre
    obtain ⟨prepared, copy, keptCopy⟩ := innerSteps.schedule env copyOwned cTick postKey keptKey
    obtain ⟨hashed, finishEvents, finished, keptFinish, finishOwned, description, finishStable⟩ :=
      finishLocal.entry_schedule finishCaller (finishScope.trans covered) env fTick prepared keptCopy
    obtain ⟨mem, returned, keptReturn⟩ :=
      returnSteps.schedule env retOwned (fTick + finishEvents.length) hashed keptFinish
    refine ⟨_, _, .inr ⟨_, _, _, _, _, _, _, _, _, _, _, pre, normalized, copy, finished, returned, rfl⟩,
      ?_, ?_, keptReturn,
      (platformSame returnSteps.platform).trans (finishStable.trans
        ((platformSame innerSteps.platform).trans (keyStable.trans (platformSame frontSteps.platform))))⟩
    · rw [description]
      exact .full room keyPath keyArgs body finishArgs
    · intro e member
      rcases List.mem_append.mp member with earlier | last
      · rcases List.mem_append.mp earlier with earlier | hashed
        · rcases List.mem_append.mp earlier with earlier | copied
          · rcases List.mem_append.mp earlier with first | keyed
            · exact preOwned e first
            · exact keyOwned e keyed
          · exact copyOwned e copied
        · exact finishOwned e hashed
      · exact retOwned e last

theorem MacCore.schedule {fast os base a j s c events o scope}
    (h : MacCore fast os base a j s c events o)
    (rights : ScopedAuthority scope a) (env : Environment scope) (tick : Nat) (m : Mem)
    (same : KeepsBorrowed scope (macEntry os j s).mem.read m.read) :
    ∃ mem, DigestScheduled fast (macSystem os) (base + destination os .mac) 56 200 a env tick
        {(macEntry os j s) with mem := m} events {o with mem := mem} ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      KeepsBorrowed scope o.mem.read mem.read ∧ FinishSHAPlatform o = FinishSHAPlatform (macEntry os j s) := by
  obtain ⟨mem,trace,run,cert,owned,kept,platform⟩ :=
    digest_scheduled h.serial (h.child.covered rights) rights env tick m same
  have eq := h.trace.same_trace cert ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  subst trace
  exact ⟨mem,run,owned,kept,platform⟩

end Crypto.Secp256k1.Sign.X86_64
