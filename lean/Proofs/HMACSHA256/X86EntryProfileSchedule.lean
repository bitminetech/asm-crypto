import Proofs.HMACSHA256.X86EntryProfileBorrow
import Proofs.HMACSHA256.X86EntryProfileSerial

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def entryShortTail (base : Val) (s : Cpu) : List Event :=
  frameReturnEvents .entry (routineAddress base entry + 0x100#64) (s.regs.get .rsp - 120#64)

def entryBefore (base : Val) (s : Cpu) (capacity : Nat) : List Event :=
  entryFrontEvents base s capacity ++ entryKeySetupEvents base (s.regs.get .rsp - 120#64)

def entryBetween (base : Val) (s : Cpu) (message : ByteList) : List Event :=
  ((((entryHeaderEvents base (s.regs.get .rdx) (s.regs.get .rsi) ++
    x86PadEvents false (routineAddress base entry + 0x72#64) (s.regs.get .rsp - 120#64) (s.regs.get .rdx) 8) ++
    entryCopySetupEvents base (s.regs.get .rsi)) ++
    copyEvents (routineAddress base entry + 0xe9#64) (s.regs.get .rsi + BitVec.ofNat 64 message.offset)
      (s.regs.get .rdx + 96#64) message.bytes.size) ++
    entryFinishSetupEvents base (s.regs.get .rsp - 120#64))

def entryAfter (base : Val) (s : Cpu) : List Event :=
  entryStatusEvents base ++ entryShortTail base s

def EntryScheduled (fast : Bool) (os : System) (base : Val) (s : Cpu) (kn mn capacity : Nat)
    (authority : Authority) {scope : BorrowScope} (env : Environment scope)
    (tick : Nat) (actual : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  let proof := profileEntryAuthority fast os base s kn mn capacity authority
  LinkedSchedule base proof env tick actual trace out ∨
  ∃ called start postKey invoke actualFinish afterFinish front normalize middle finishEvents tail,
    LinkedSchedule base proof env tick actual front start ∧
    EntryKeyScheduled fast os (routineAddress base key) called kn proof env
      (tick + front.length) start normalize postKey ∧
    LinkedSchedule base proof env (tick + front.length + normalize.length) postKey middle actualFinish ∧
    EntryFinishScheduled fast os (routineAddress base finish) invoke (capacity - 8) proof env
      (tick + front.length + normalize.length + middle.length) actualFinish finishEvents afterFinish ∧
    LinkedSchedule base proof env
      (tick + front.length + normalize.length + middle.length + finishEvents.length) afterFinish tail out ∧
    trace = front ++ normalize ++ middle ++ finishEvents ++ tail

inductive EntryTrace (fast : Bool) (os : System) (base : Val) (s : Cpu) (input message : ByteList)
    (kn capacity : Nat) (auth : Authority) : List Event → Prop where
  | short (small : capacity < hmacScratchRequired message) :
      EntryTrace fast os base s input message kn capacity auth (entryFrontEvents base s capacity ++ entryShortTail base s)
  | full {called postKey invoke after : Cpu} {normal : List Event}
      (room : hmacScratchRequired message ≤ capacity)
      (keyPath : EntryKeyPath fast os (routineAddress base key) called input kn auth normal postKey)
      (keyArgs : EntryKeyArguments s called)
      (body : ProfileFinishBody fast os (routineAddress base finish) (enteredFrame .finish invoke) after
        (hmacInner message (hmacKey input) capacity) (hmacKey input) (capacity - 8) auth)
      (finishArgs : EntryFinishArguments s invoke) :
      EntryTrace fast os base s input message kn capacity auth
        (entryBefore base s capacity ++ normal ++ entryBetween base s message ++
          (finishProfileFront fast os (routineAddress base finish) invoke ++ body.innerEvents ++
           finishProfileMiddle fast os (routineAddress base finish) invoke ++ body.outerEvents ++
           finishProfileTail (routineAddress base finish) invoke) ++ entryAfter base s)

theorem EntryTrace.same_trace {fast os base s t k l m n kn ln capacity a b xs ys}
    (left : EntryTrace fast os base s k m kn capacity a xs)
    (right : EntryTrace fast os base t l n ln capacity b ys)
    (same : EntryPublic s t k l m n) : xs = ys := by
  have need : hmacScratchRequired m = hmacScratchRequired n := by
    simp only [hmacScratchRequired, same.messageCount]
  cases left with
  | short small =>
    cases right with
    | short => simp only [entryFrontEvents, entryShortTail, same.stack, same.scratch, same.message]
    | full room => omega
  | full room keyPath kl body fl =>
    cases right with
    | short small => omega
    | full _ rightPath kr other fr =>
      have keys := keyPath.same_trace rightPath
        ⟨kl.stack.trans ((congrArg (· - 128#64) same.stack).trans kr.stack.symm),
          kl.source.trans (same.key.trans kr.source.symm),
          kl.dest.trans ((congrArg (· - 120#64) same.stack).trans kr.dest.symm),
          same.keyOffset, same.keyCount⟩
      have fs := fl.stack.trans ((congrArg (· - 128#64) same.stack).trans fr.stack.symm)
      have fk := fl.keyBlock.trans ((congrArg (· - 120#64) same.stack).trans fr.keyBlock.symm)
      obtain ⟨inner, outer⟩ := body.same_nested_trace other
        ⟨fs, fl.source.trans ((congrArg (· + 8#64) same.scratch).trans fr.source.symm),
          fk, fl.dest.trans (same.output.trans fr.dest.symm), rfl,
          by simp only [hmacInner_length, same.messageCount]⟩
      simp only [keys, inner, outer, entryBefore, entryFrontEvents, entryBetween, entryAfter, entryShortTail,
        finishProfileFront, finishProfileMiddle, finishProfileTail, finishAfterPrologue, fs, fk,
        same.stack, same.scratch, same.message, same.messageOffset, same.messageCount]

def entryInstructionCount (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (input message : ByteList) (capacity : Nat) : Nat :=
  if capacity < hmacScratchRequired message then
    (entryFrontEvents base s capacity ++ entryShortTail base s).length
  else
    let inner := hmacInner message (hmacKey input) capacity
    let keyBase := routineAddress base key
    let keyCount := if input.bytes.size ≤ 64 then
      (acceleratedKeyShortEvents keyBase (entryKeyContext s) input).length
    else
      (entryKeyFront fast os keyBase (entryKeyContext s)).length + finishHashSteps fast input +
        (entryKeyTail keyBase (entryKeyContext s)).length
    (entryBefore base s capacity).length + keyCount + (entryBetween base s message).length +
      (50 + finishHashSteps fast inner + finishHashSteps fast (hmacOuter (hmacKey input) (sha256 inner).2)) +
      (entryAfter base s).length

theorem EntryTrace.length_eq {fast os base s k m kn capacity a trace}
    (path : EntryTrace fast os base s k m kn capacity a trace) :
    trace.length = entryInstructionCount fast os base s k m capacity := by
  cases path with
  | short small => exact (if_pos small).symm
  | @full called postKey invoke after normal room ran args body _ =>
    obtain ⟨contextSp, contextIn, contextOut⟩ :=
      sha_trace_context s (s.regs.get .rsp - 128#64) (s.regs.get .rdi) (s.regs.get .rsp - 120#64)
    have sp : called.regs.get .rsp = (entryKeyContext s).regs.get .rsp := args.stack.trans contextSp.symm
    have src : called.regs.get .rdi = (entryKeyContext s).regs.get .rdi := args.source.trans contextIn.symm
    have dst : called.regs.get .rsi = (entryKeyContext s).regs.get .rsi := args.dest.trans contextOut.symm
    have finishCount := profile_finish_instruction_count body rfl
    simp only [entryInstructionCount, if_neg (Nat.not_lt.mpr room), List.length_append, finishCount]
    cases ran with
    | short fits => simp only [if_pos fits, acceleratedKeyShortEvents, keyFrontEvents, sp, src, dst]
    | long large _ _ hash _ _ _ _ =>
      simp only [if_neg (Nat.not_le.mpr large), List.length_append, finish_hash_length hash, entryKeyFront,
        entryKeyTail, keyFrontEvents, sp, src, dst]

theorem EntryTrace.last_return {fast os base s k m kn capacity a trace}
    (path : EntryTrace fast os base s k m kn capacity a trace) :
    trace.getLast? = (entryShortTail base s).getLast? := by
  cases path <;> simp only [List.getLast?_append, entryAfter, entryShortTail, frameReturnEvents, restoreEvents, returnSlots,
    List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or]

theorem profile_entry_scheduled_in_scope {fast os base s input message kn mn capacity authority}
    (caller : ProfileEntryCaller fast os base s input message kn mn capacity authority)
    {scope : BorrowScope} (covered : NestedScope (profileEntryScope fast os base s kn mn capacity) scope)
    (env : Environment scope) (tick : Nat) (initial : Mem)
    (keptInitial : KeepsBorrowed scope s.mem.read initial.read) :
    ∃ serial out trace,
      EntryScheduled fast os base s kn mn capacity authority env tick {s with mem := initial} trace out ∧
      EntryTrace fast os base s input message kn capacity (profileEntryAuthority fast os base s kn mn capacity authority) trace ∧
      ProfileEntryResult fast s serial input message capacity ∧
      (∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∃ mem : Mem, out = {serial with mem := mem} ∧
        KeepsBorrowed scope serial.mem.read mem.read) ∧
      FinishSHAPlatform serial = FinishSHAPlatform s := by
  let proof := profileEntryAuthority fast os base s kn mn capacity authority
  have rights := profile_entry_scoped fast os base s kn mn capacity authority
  obtain ⟨serial, path, result⟩ := profile_entry_serial fast os base s input message kn mn capacity proof
    (profile_entry_narrowed caller) (profile_entry_no_code_write caller)
  cases path with
  | short small _ _ run =>
    have owned e h := covered.widen (run.borrowed_accesses rights e h)
    obtain ⟨mem, steps, kept⟩ := run.schedule env owned tick initial keptInitial
    exact ⟨_, _, _, .inl (steps), .short small, result, owned, ⟨mem, rfl, kept⟩, platformSame run.platform⟩
  | @full _ called _ _ _ _ _ invoke _ _ keyTrace room _ _ keyPath keyArgs keyScope _ _ _ _ _
      finishRan finishCaller finishArgs finishScope _ _ frontSteps innerSteps returnSteps =>
    obtain ⟨after, body, finishLocal, _⟩ := finishRan
    have preOwned e h := covered.widen (frontSteps.borrowed_accesses rights e h)
    have copyOwned e h := covered.widen (innerSteps.borrowed_accesses rights e h)
    have retOwned e h := covered.widen (returnSteps.borrowed_accesses rights e h)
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
    refine ⟨_, _, _, .inr ⟨_, _, _, _, _, _, _, _, _, _, _, pre, normalized, copy, finished, returned, rfl⟩,
      ?_, result, ?_, ⟨mem, rfl, keptReturn⟩,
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

theorem profile_entry_scheduled {fast os base s input message kn mn capacity authority}
    (caller : ProfileEntryCaller fast os base s input message kn mn capacity authority)
    (env : Environment (profileEntryScope fast os base s kn mn capacity)) (tick : Nat) :
    ∃ serial out trace,
      EntryScheduled fast os base s kn mn capacity authority env tick s trace out ∧
      EntryTrace fast os base s input message kn capacity (profileEntryAuthority fast os base s kn mn capacity authority) trace ∧
      ProfileEntryResult fast s serial input message capacity ∧
      (∀ e ∈ trace, CallAccess (profileEntryScope fast os base s kn mn capacity) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∃ mem : Mem, out = {serial with mem := mem} ∧
        KeepsBorrowed (profileEntryScope fast os base s kn mn capacity) serial.mem.read mem.read) ∧
      FinishSHAPlatform serial = FinishSHAPlatform s := by
  exact profile_entry_scheduled_in_scope caller ⟨fun _ h => h, fun _ h => h⟩ env tick s.mem
    (KeepsBorrowed.refl _ _)

end Crypto.HMACSHA256.X86_64
