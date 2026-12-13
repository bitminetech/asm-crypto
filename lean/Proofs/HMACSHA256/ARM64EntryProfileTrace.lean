import Proofs.HMACSHA256.ARM64EntryProfileSerial

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.ARM64.CallFrame (State)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ProfileEntrySerial.same_trace {fast os base s t a b m n extent extent' capacity authority authority'
    scope scope' left right out other}
    (x : ProfileEntrySerial fast os base s a m extent capacity authority scope left out)
    (y : ProfileEntrySerial fast os base t b n extent' capacity authority' scope' right other)
    (same : EntryPublic s.cpu t.cpu a b m n) : left = right := by
  have front : entryPrefixEvents base s.cpu capacity m.bytes.size =
      entryPrefixEvents base t.cpu capacity n.bytes.size := by
    simp only [entryPrefixEvents, same.pc, same.sp, same.scratch, same.message, same.messageCount]
  have ret : entryReturnEvents base s.cpu = entryReturnEvents base t.cpu := by
    simp only [entryReturnEvents, same.sp, same.link]
  have required : hmacScratchRequired m = hmacScratchRequired n := by
    simp only [hmacScratchRequired, same.messageCount]
  have stack := congrArg (· - 160#64) same.sp
  have block := congrArg (· + 96#64) stack
  cases x with
  | small short =>
    cases y with
    | small => rw [front, ret]
    | full enough => omega
  | full enough _ _ keyA _ keyRunA _ _ _ copyA copyTraceA _ _ finA _ bodyA =>
    cases y with
    | small short => omega
    | full _ _ _ keyB _ keyRunB _ _ _ copyB copyTraceB _ _ finB _ bodyB =>
      have key := keyRunA.same_trace keyRunB
        ⟨keyA.stack.trans (stack.trans keyB.stack.symm), keyA.link.trans keyB.link.symm,
          keyA.source.trans (same.key.trans keyB.source.symm),
          keyA.dest.trans (block.trans keyB.dest.symm), same.keyOffset, same.keyCount⟩
      have copy := copyTraceA.same_trace copyTraceB (copyA.pc.trans copyB.pc.symm)
        (copyA.stack.trans (stack.trans copyB.stack.symm))
        (copyA.message.trans (same.message.trans copyB.message.symm))
        (copyA.scratch.trans (same.scratch.trans copyB.scratch.symm)) same.messageOffset same.messageCount
      have finish := bodyA.same_complete_trace bodyB
        ⟨finA.pc.trans finB.pc.symm, finA.stack.trans (stack.trans finB.stack.symm),
          finA.source.trans ((congrArg (· + 8#64) same.scratch).trans finB.source.symm),
          finA.keyBlock.trans (block.trans finB.keyBlock.symm), finA.dest.trans (same.mac.trans finB.dest.symm),
          finA.link.trans finB.link.symm, rfl, by simp only [hmacInner_length, same.messageCount]⟩
      simp only [front, ret, key, copy, finish, stack]

def entryIdentity (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance _ := id
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  accesses _ _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl

private theorem ScopedPermissions.resumeCells {scope : BorrowScope} {before after : Arm64.Memory}
    (permissions : ScopedPermissions scope before)
    (frame : ∀ p, ¬ scope.exclusive p → after.cells p = before.cells p) :
    ScopedPermissions scope after := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    by_cases inside : scope.exclusive p
    · exact .inr inside
    · have same : after.perm p = before.perm p := by simp [Arm64.Memory.perm, frame p inside]
      exact permissions.read p (same ▸ h)
  · intro p h
    by_cases inside : scope.exclusive p
    · exact .inr inside
    · have same : after.perm p = before.perm p := by simp [Arm64.Memory.perm, frame p inside]
      exact permissions.execute p (same ▸ h)
  · intro p h
    by_cases inside : scope.exclusive p
    · exact inside
    · have same : after.perm p = before.perm p := by simp [Arm64.Memory.perm, frame p inside]
      exact permissions.write p (same ▸ h)

theorem ProfileEntrySerial.owned {fast os base s a m extent capacity authority scope trace out}
    (path : ProfileEntrySerial fast os base s a m extent capacity authority scope trace out)
    (permissions : ScopedPermissions scope s.cpu.mem) (live : out.cpu.status = .Running) :
    ∀ e ∈ trace, CallAccess scope (observedAccessEvent e) := by
  cases path with
  | small _ localRun _ => exact localRun.finish_owned permissions live
  | full _ front _ _ keyLive keyRun keyOwned keyFrame _ _ _ mid _ _ finishCaller finishBody coverage
      _ finishFrame finishLive tail _ =>
    have first := front.finish_scoped permissions
    have afterKey := first.resumeCells keyFrame
    have beforeFinish := mid.finish_scoped afterKey
    have epilogue := beforeFinish.resumeCells finishFrame
    obtain ⟨_, _, alternate, _, finishOwned, _, _, _⟩ := profile_finish_scheduled finishCaller (entryIdentity _) 0
    have same := finishBody.same_complete_trace alternate ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro e member
    simp only [List.mem_append] at member
    rcases member with ((((firstHalf | keyEvent) | copyEvent) | finishEvent) | last)
    · exact front.finish_owned permissions keyLive e (List.mem_append.mpr firstHalf)
    · exact keyOwned e keyEvent
    · exact mid.finish_owned afterKey finishCaller.live e (List.mem_append.mpr copyEvent)
    · exact lift_sha_access (finishOwned e (same ▸ finishEvent)) coverage.readable coverage.writable
    · exact tail.finish_owned epilogue live e (List.mem_append.mpr last)

end Crypto.HMACSHA256.ARM64
