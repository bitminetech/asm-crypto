import Proofs.HMACSHA256.X86KeyFullSerial
import Proofs.HMACSHA256.X86FinishSchedule
import Proofs.HMACSHA256.X86ScalarKeySchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline FinishProfile
open KeyProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure NestedScope (sub outer : BorrowScope) : Prop where
  readable : ∀ p, sub.protected p → outer.protected p
  exclusive : ∀ p, sub.exclusive p → outer.exclusive p

theorem NestedScope.trans {a b c : BorrowScope} (first : NestedScope a b) (second : NestedScope b c) :
    NestedScope a c := ⟨fun p h => second.readable p (first.readable p h),
      fun p h => second.exclusive p (first.exclusive p h)⟩

theorem NestedScope.widen {a b : BorrowScope} (scope : NestedScope a b) {event : AccessEvent}
    (access : CallAccess a event) : CallAccess b event :=
  ⟨fun p h => scope.readable p (access.1 p h), fun p h => scope.exclusive p (access.2.1 p h), access.2.2⟩

def EntryFinishScheduled (fast : Bool) (os : System) (base : Val) (src : Cpu) (extent : Nat)
    (authority : Authority) {scope : BorrowScope} (env : Environment scope) (tick : Nat)
    (actual : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  ∃ called hashed prepared hashedAgain front digest middle outer tail,
    ProfileScheduledSteps (x86Finish os fast) base (profileFinishAuthority fast os base src extent authority)
      env tick actual front called ∧
    FinishHashScheduled fast (x86SHATarget os fast base) env (tick + front.length) called digest hashed ∧
    ProfileScheduledSteps (x86Finish os fast) base (profileFinishAuthority fast os base src extent authority)
      env (tick + front.length + digest.length) hashed middle prepared ∧
    FinishHashScheduled fast (x86SHATarget os fast base) env
      (tick + front.length + digest.length + middle.length) prepared outer hashedAgain ∧
    ProfileScheduledSteps (x86Finish os fast) base (profileFinishAuthority fast os base src extent authority)
      env (tick + front.length + digest.length + middle.length + outer.length) hashedAgain tail out ∧
    trace = front ++ digest ++ middle ++ outer ++ tail

theorem ProfileFinishLocalSteps.entry_schedule {fast os base s after out inner key extent authority}
    {body : ProfileFinishBody fast os base (enteredFrame .finish s) after inner key extent authority}
    (localRun : ProfileFinishLocalSteps fast os base s after out inner key extent authority body)
    (caller : ProfileFinishCaller fast os base s inner key extent authority) {scope : BorrowScope}
    (covered : NestedScope (profileFinishScope fast os base s extent) scope)
    (env : Environment scope) (tick : Nat) (mem : Mem) (keeps : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ final trace, EntryFinishScheduled fast os base s extent authority env tick {s with mem := mem}
        trace {out with mem := final} ∧ KeepsBorrowed scope out.mem.read final.read ∧
      (∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      trace = finishProfileFront fast os base s ++ body.innerEvents ++ finishProfileMiddle fast os base s ++
        body.outerEvents ++ finishProfileTail base s ∧ FinishSHAPlatform out = FinishSHAPlatform s := by
  let before := localRun.enter.append localRun.innerCall
  let between := ((localRun.header.append localRun.mask).append localRun.pad).append localRun.outerCall
  let done := localRun.exit
  have narrowed : ScopedAuthority (profileFinishScope fast os base s extent)
      (profileFinishAuthority fast os base s extent authority) :=
    ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
  have beforeOwned := fun e h => covered.widen (before.borrowed_accesses narrowed e h)
  have betweenOwned := fun e h => covered.widen (between.borrowed_accesses narrowed e h)
  have doneOwned := fun e h => covered.widen (done.borrowed_accesses narrowed e h)
  obtain ⟨innerScope, outerScope⟩ := finish_nested_scopes caller body
  have near := (show NestedScope _ _ from ⟨innerScope.1, innerScope.2⟩).trans covered
  have far := (show NestedScope _ _ from ⟨outerScope.1, outerScope.2⟩).trans covered
  obtain ⟨start, first, keptFirst⟩ := before.schedule env beforeOwned tick mem keeps
  obtain ⟨innerMem, innerPath, keptInner, innerOwned⟩ :=
    finish_hash_schedule body.innerEntry body.innerHash scope near.readable near.exclusive env _ start keptFirst
  obtain ⟨second, middle, keptMiddle⟩ := between.schedule env betweenOwned _ innerMem keptInner
  obtain ⟨outerMem, outerPath, keptOuter, outerOwned⟩ :=
    finish_hash_schedule body.outerEntry body.outerHash scope far.readable far.exclusive env _ second keptMiddle
  obtain ⟨final, tail, keptTail⟩ := done.schedule env doneOwned _ outerMem keptOuter
  have stable {a b : Cpu} (same : platformState a = platformState b) :
      FinishSHAPlatform a = FinishSHAPlatform b :=
    congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) same
  refine ⟨final, _, ⟨_, _, _, _, _, _, _, _, _, first, innerPath, middle, outerPath, tail, rfl⟩,
    keptTail, ?_, ?_, (stable done.platform).trans (body.outerResult.platform.trans
      ((stable between.platform).trans (body.innerResult.platform.trans (stable before.platform))))⟩
  · intro e member
    simp only [List.mem_append] at member
    rcases member with ((((h | h) | h) | h) | h)
    · exact beforeOwned e (by simpa only [List.mem_append] using h)
    · exact innerOwned e h
    · exact betweenOwned e (by simpa only [List.mem_append] using h)
    · exact outerOwned e h
    · exact doneOwned e h
  · rw [← localRun.frontPublic, ← localRun.middlePublic, ← localRun.tailPublic]

def entryKeyFront (fast : Bool) (os : System) (base : Val) (s : Cpu) : List Event :=
  keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents fast os base (s.regs.get .rsp - 56#64)

def entryKeyTail (base : Val) (s : Cpu) : List Event :=
  frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)

structure KeyHashGeometry (s entered : Cpu) (base : Val) : Prop where
  stack : entered.regs.get .rsp = s.regs.get .rsp - 64#64
  source : entered.regs.get .rdi = s.regs.get .rdi
  digest : entered.regs.get .rsi = s.regs.get .rsi
  link : entered.mem.readSize .q (entered.regs.get .rsp) = base + 0x44#64

inductive EntryKeyPath (fast : Bool) (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) : List Event → Cpu → Prop where
  | short {out}
      (count : input.bytes.size ≤ 64)
      (steps : ProfileRoutineSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent authority)
        s (acceleratedKeyShortEvents base s input) out) :
      EntryKeyPath fast os base s input extent authority (acceleratedKeyShortEvents base s input) out
  | long {entered hashed out trace}
      (count : 64 < input.bytes.size)
      (front : ProfileRoutineSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent authority)
        s (entryKeyFront fast os base s) entered)
      (callee : FinishSHAEntry fast (relocatedKeyTarget os fast base) entered input extent authority)
      (hash : FinishSHAExecution fast (relocatedKeyTarget os fast base) entered hashed input extent authority trace)
      (tail : ProfileRoutineSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent authority)
        hashed (entryKeyTail base s) out)
      (grants : NestedScope (nestedFinishScope fast (relocatedKeyTarget os fast base) entered extent)
        (profileKeyScope fast os base s extent))
      (geometry : KeyHashGeometry s entered base) (platform : FinishSHAPlatform hashed = FinishSHAPlatform entered) :
      EntryKeyPath fast os base s input extent authority (entryKeyFront fast os base s ++ trace ++ entryKeyTail base s) out

theorem entry_key_serial {fast os base s input extent authority}
    (g : ProfileKeyCaller fast os base s input extent authority) :
    ∃ out trace, ProfileSerialSteps fast os base s out input extent authority ∧
      EntryKeyPath fast os base s input extent authority trace out ∧ ProfileSerialResult fast s out input := by
  by_cases small : input.bytes.size ≤ 64
  · obtain ⟨out, steps, result⟩ := profile_key_short_first_return fast os base s input extent authority g small
    exact ⟨out, _, .inl ⟨small, steps⟩, .short small steps, result⟩
  have long := Nat.lt_of_not_ge small
  cases fast
  · obtain ⟨tested, _, after, out, events, front, pc, sp, src, dst, rfl, callee, hash, tail, result⟩ :=
      scalar_key_long_first_return os base s input extent authority g long
    let call := profileSHAEnter false os base tested
    obtain ⟨inReg, outReg, stackReg, pushed⟩ := profile_sha_registers false os base tested
    have link : call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64 := by
      rw [pushed, stackReg, read64_write64, pc, BitVec.add_assoc]
      rfl
    have stack : call.regs.get .rsp = s.regs.get .rsp - 64#64 := by
      rw [stackReg, sp, BitVec.sub_sub]
      rfl
    obtain ⟨reads, writes⟩ := scalar_sha_scope os base s tested input extent authority g sp src dst
    exact ⟨out, _, .inr ⟨long, call, after, front, hash.publicTrace ▸ hash.execution, tail⟩,
      .long long front callee hash tail ⟨reads, writes⟩
        ⟨stack, inReg.trans src, outReg.trans dst, link⟩ (congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) hash.platform), result⟩
  · obtain ⟨tested, _, after, out, events, front, pc, sp, src, dst, rfl, callee, hash, tape, _, tail, result⟩ :=
      accelerated_key_long_first_return os base s input extent authority g long
    let call := acceleratedSHAEnter os base tested
    obtain ⟨inReg, outReg, stackReg, pushed⟩ := accelerated_sha_registers os base tested
    have link : call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64 := by
      rw [pushed, stackReg, read64_write64, pc, BitVec.add_assoc]
      rfl
    have stack : call.regs.get .rsp = s.regs.get .rsp - 64#64 := by
      rw [stackReg, sp, BitVec.sub_sub]
      rfl
    obtain ⟨reads, writes⟩ := sha_scope os base s tested input extent authority g sp src dst
    have widen (p : Val) (hp : (nestedFinishScope true (relocatedKeyTarget os true base) call extent).protected p) :
        (profileKeyScope true os base s extent).protected p := by
      apply reads
      rcases hp with ((arg | code) | ret) | work
      · exact .inl (.inl (.inl arg))
      · exact .inl (.inl (.inr code))
      · exact .inr ret
      · exact .inl (.inr work)
    have hashSteps := Crypto.X86_64.SHA.runObserved.toSteps hash
    rw [tape] at hashSteps
    exact ⟨out, _, .inr ⟨long, call, after, front, ⟨events, hash⟩, tail⟩,
      .long long front callee ⟨events, hash, tape, rfl⟩ tail ⟨widen, writes⟩
        ⟨stack, inReg.trans src, outReg.trans dst, link⟩
        (hashSteps.toLoaded.platform (Crypto.X86_64.SHA.native_tape_platform input.bytes)), result⟩

theorem EntryKeyPath.same_trace {fast os base s t a b n m auth auth' xs ys out other}
    (left : EntryKeyPath fast os base s a n auth xs out)
    (right : EntryKeyPath fast os base t b m auth' ys other)
    (same : KeyPublic s t a b) : xs = ys := by
  have count := same.count
  cases left with
  | short small =>
    cases right with
    | short => simp only [acceleratedKeyShortEvents, keyFrontEvents, same.stack, same.input, same.output, same.offset, count]
    | long large => omega
  | long large _ entryL hashL _ _ argsL _ =>
    cases right with
    | short small => omega
    | long _ _ entryR hashR _ _ argsR _ =>
      have hash := finish_hash_same_trace entryL entryR hashL hashR
        (argsL.stack.trans ((congrArg (· - 64#64) same.stack).trans argsR.stack.symm))
        (argsL.source.trans (same.input.trans argsR.source.symm))
        (argsL.digest.trans (same.output.trans argsR.digest.symm)) same.offset count (argsL.link.trans argsR.link.symm)
      simp only [hash, entryKeyFront, entryKeyTail, keyFrontEvents, same.stack, same.input, same.output]

def EntryKeyScheduled (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat)
    (authority : Authority) {scope : BorrowScope} (env : Environment scope) (tick : Nat)
    (actual : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  let proof := profileKeyAuthority fast os base s extent authority
  ProfileScheduledSteps (x86Key os fast) base proof env tick actual trace out ∨
  ∃ called hashed first hash last,
    ProfileScheduledSteps (x86Key os fast) base proof env tick actual first called ∧
    FinishHashScheduled fast (relocatedKeyTarget os fast base) env (tick + first.length) called hash hashed ∧
    ProfileScheduledSteps (x86Key os fast) base proof env (tick + first.length + hash.length) hashed last out ∧
    trace = first ++ hash ++ last

def platformSame {a b : Cpu} (same : platformState a = platformState b) :
    FinishSHAPlatform a = FinishSHAPlatform b :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) same

theorem EntryKeyPath.schedule {fast os base s input extent authority trace out}
    (path : EntryKeyPath fast os base s input extent authority trace out) {scope : BorrowScope}
    (covered : NestedScope (profileKeyScope fast os base s extent) scope)
    (env : Environment scope) (tick : Nat) (mem : Mem) (keeps : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ final, EntryKeyScheduled fast os base s extent authority env tick {s with mem := mem} trace {out with mem := final} ∧
      KeepsBorrowed scope out.mem.read final.read ∧
      (∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      FinishSHAPlatform out = FinishSHAPlatform s := by
  have localRights := profile_scope_proof fast os base s extent authority
  cases path with
  | short _ run =>
    have owned := fun e h => covered.widen (run.borrowed_accesses localRights e h)
    obtain ⟨out, steps, preserved⟩ := run.schedule env owned tick mem keeps
    exact ⟨out, .inl steps, preserved, owned, platformSame run.platform⟩
  | @long entered hashed _ trace _ front entry hash tail grants _ platform =>
    have outside := grants.trans covered
    have preOwned := fun e h => covered.widen (front.borrowed_accesses localRights e h)
    have retOwned := fun e h => covered.widen (tail.borrowed_accesses localRights e h)
    let hashTick := tick + (entryKeyFront fast os base s).length
    obtain ⟨start, first, keptFirst⟩ := front.schedule env preOwned tick mem keeps
    obtain ⟨after, hashed, keptHash, hashOwned⟩ :=
      finish_hash_schedule entry hash scope outside.readable outside.exclusive env hashTick start keptFirst
    obtain ⟨final, last, keptLast⟩ := tail.schedule env retOwned (hashTick + trace.length) after keptHash
    refine ⟨final, .inr ⟨_, _, _, _, _, first, hashed, last, rfl⟩, keptLast, ?_,
      (platformSame tail.platform).trans (platform.trans (platformSame front.platform))⟩
    intro e membership
    rcases List.mem_append.mp membership with before | ended
    · rcases List.mem_append.mp before with started | hashSeen
      · exact preOwned e started
      · exact hashOwned e hashSeen
    · exact retOwned e ended

end Crypto.HMACSHA256.X86_64
