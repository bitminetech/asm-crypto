import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestChild
open private transport_result from Proofs.KzgCellChallenge.RISCVSchedule
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Reg CPU Access BorrowAgreement MemorySchedule TimingProfile memoryEvent accessTrace callCode)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)


open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read restricted_write)
open Crypto.Kzg.ComputeCells.RISCV64 (Readable)

variable {outer : BorrowScope}

structure Ambient {image : Image} {base : Addr} (c : FullInvocation image base) (outer : BorrowScope) where
  wide : Delegated outer (c.toInvocation.scope)
  source : CPU
  seen : c.cpu = view (c.toInvocation.scope) source
  schedule : MemorySchedule outer.protected
  firstTick : Nat
  first : CPU
  agrees : BorrowAgreement outer.protected source first
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine first
  placement : c.Placement
  ram : ∀ p, outer.protected p → RAMWindow p 1

open Crypto.Kzg.Challenge.RISCV64 (replay_readable replay_writable)
def WideScheduled {image : Image} {base : Addr} {c : FullInvocation image base} (env : Ambient c outer)
    (head sha edge start body finish tail : List (List Access)) (inner : CPU) (out : CPU × Machine) : Prop :=
  (∃ entry hashed before middle multiplied done : CPU,
    ∃ a b k l m n : Machine,
      ScalarRun env.schedule env.firstTick env.machine env.first head a entry ∧
      runScheduled env.schedule unitTiming (env.firstTick + head.length) a entry sha.length =
        some (b, hashed, accessTrace (callCode c.args.sha.bytes.size) inner,
          unitTiming.runCost (callCode c.args.sha.bytes.size) inner) ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length) b hashed edge k before ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length) k before start l middle ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length + start.length) l middle body m multiplied ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length + start.length + body.length) m multiplied finish n done ∧
      ScalarRun env.schedule (env.firstTick + head.length + sha.length + edge.length + start.length + body.length + finish.length)
        n done tail out.2 out.1) ∧
  StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

def WideExecution {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) (events : List (List Access)) (out : CPU × Machine) : Prop :=
  ∃ (inner : CPU) (head sha edge start body finish tail : List (List Access)),
    WideScheduled env head sha edge start body finish tail inner out ∧
      events = head ++ sha ++ edge ++ start ++ body ++ finish ++ tail

structure OuterResult {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) (actual : CPU) : Prop where
  value : Result c (view (c.toInvocation.scope) actual)
  keeps : ∀ p, outer.protected p → ¬(c.toInvocation.scope).exclusive p → actual.mem.cells p = env.source.mem.cells p
  readable : ∀ p, outer.protected p → Readable actual.mem env.source.mem p
  writable : ∀ p, outer.exclusive p → env.source.mem.canWrite p 1 = true → actual.mem.canWrite p 1 = true

private theorem lift_result {image : Image} {base : Addr} {c : FullInvocation image base}
    (env : Ambient c outer) {small serial actual : CPU} (res : Result c small)
    (eq : small = view (c.toInvocation.scope) serial) (agree : BorrowAgreement outer.protected serial actual)
    (off : ∀ p, ¬(c.toInvocation.scope).exclusive p → serial.mem.cells p = env.source.mem.cells p)
    (read : ∀ p, (c.toInvocation.scope).protected p → small.mem.canRead p 1 = true)
    (write : ∀ p, (c.toInvocation.scope).exclusive p → small.mem.canWrite p 1 = true) :
    OuterResult env actual := by
  have same : BorrowAgreement (c.toInvocation.scope).protected small (view (c.toInvocation.scope) actual) := by
    rw [eq]
    refine ⟨agree.pc,agree.registers,?_⟩
    intro p hit
    simp only [view_mem,restrictMem,agree.memory p (env.wide.protects p hit)]
  have keeps := fun p hit h => (agree.memory p hit).symm.trans (off p h)
  refine ⟨transport_result same res,keeps,?_,?_⟩
  · intro p hit ok
    by_cases own : (c.toInvocation.scope).exclusive p
    · apply Readable.same (agree.memory p hit).symm
      have allowed := read p (.inr own)
      rw [eq,view_mem,restricted_read (fun i hi => by
        have zero : i = 0 := by omega
        subst i
        simpa using (show (c.toInvocation.scope).protected p from .inr own))] at allowed
      exact allowed
    · exact Readable.same (keeps p hit own) ok
  · intro p hit ok
    by_cases own : (c.toInvocation.scope).exclusive p
    · have allowed := write p own
      rw [eq,view_mem,restricted_write (fun i hi => by
        have zero : i = 0 := by omega
        subst i
        simpa using own)] at allowed
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,
        ← agree.memory p (.inr hit)] using allowed
    · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,
        keeps p (.inr hit) own] using ok

theorem compose_wide {image : Image} {base : Addr} {c : FullInvocation image base} (env : Ambient c outer)
    {s inner hashed entry mid middle before out : CPU} {ops : List Op}
    {initialEvents hashEdge sha edge start body finish tail : List (List Access)}
    (prior : Replay image.chunks base c.cpu ops initialEvents s)
    (h : NativeHashLinked c.toInvocation s inner hashed hashEdge sha)
    (d : NativeDigestLinked c hashed entry mid middle before edge start body finish)
    (leave : Replay image.chunks base before returnOps tail out) (finished : Result c out) :
    ∃ actual, WideScheduled env (initialEvents ++ hashEdge) sha edge start body finish tail inner actual ∧
      OuterResult env actual.1 ∧
      ∀ e ∈ (initialEvents ++ hashEdge) ++ sha ++ edge ++ start ++ body ++ finish ++ tail,
        ∀ a ∈ e, CallAccess c.toInvocation.scope (memoryEvent a) := by
  obtain ⟨child, projected, digest⟩ := d.child
  have initial := SharedFrame.initial c
  have prefixPath := prior.append h.wrapper
  have childFrame := initial.replay prefixPath
  have hashedFrame := childFrame.after_sha h
  have entryFrame := hashedFrame.replay d.edgePath
  have middleFrame := entryFrame.replay digest.wrapper
  have productFrame := middleFrame.replay digest.multiply
  have beforeFrame := productFrame.replay digest.returnPath
  let head := initialEvents ++ hashEdge
  obtain ⟨rA,a, atSHA, headRun, viewA, sysA, eqA,seenA,offA⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper prefixPath initial env.firstTick
    env.source env.seen env.agrees env.board env.initial
  obtain ⟨rB,b, afterSHA, shaRun, viewB, eqB, sysB,seenB,offB⟩ := outer_sha h childFrame env.placement env.wide env.schedule
    (env.firstTick + head.length) rA atSHA seenA eqA (env.board.of_system sysA) viewA
  have sysAB := sysA.trans sysB
  obtain ⟨rK,k, afterEdge, edgeRun, viewK, sysK, eqK,seenK,offK⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper d.edgePath hashedFrame
    (env.firstTick + head.length + sha.length) rB seenB eqB (env.board.of_system sysAB) viewB
  have sysAK := sysAB.trans sysK
  obtain ⟨rL,l, afterEarly, earlyRun, viewL, sysL, eqL,seenL,offL⟩ := wide_fragment env.placement env.wide env.schedule env.ram .digest digest.wrapper entryFrame
    (env.firstTick + head.length + sha.length + edge.length) rK seenK eqK (env.board.of_system sysAK) viewK
  have sysAL := sysAK.trans sysL
  obtain ⟨rM,m, afterBody, bodyRun, viewM, sysM, eqM,seenM,offM⟩ := wide_fragment env.placement env.wide env.schedule env.ram .multiply digest.multiply middleFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length) rL seenL eqL (env.board.of_system sysAL) viewL
  have sysAM := sysAL.trans sysM
  obtain ⟨rN,n, afterLate, lateRun, viewN, sysN, eqN,seenN,offN⟩ := wide_fragment env.placement env.wide env.schedule env.ram .digest digest.returnPath productFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length + body.length) rM seenM eqM (env.board.of_system sysAM) viewM
  have sysAN := sysAM.trans sysN
  obtain ⟨rFinal,final, actual, tailRun, viewFinal, sysFinal, eqFinal,seenFinal,offFinal⟩ := wide_fragment env.placement env.wide env.schedule env.ram .wrapper leave beforeFrame
    (env.firstTick + head.length + sha.length + edge.length + start.length + body.length + finish.length) rN seenN eqN (env.board.of_system sysAN) viewN
  refine ⟨(actual, final), ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, headRun, shaRun,
    edgeRun, earlyRun, bodyRun, lateRun, tailRun⟩, viewFinal, sysAN.trans sysFinal⟩, ?_, ?_⟩
  · apply lift_result env finished seenFinal eqFinal
    · intro p notOwned
      exact (offFinal p notOwned).trans ((offN p notOwned).trans ((offM p notOwned).trans
        ((offL p notOwned).trans ((offK p notOwned).trans ((offB p notOwned).trans (offA p notOwned))))))
    · intro p hit
      exact replay_readable leave p 1 (replay_readable digest.returnPath p 1
        (replay_readable digest.multiply p 1 (replay_readable digest.wrapper p 1
        (replay_readable d.edgePath p 1 ((h.path.permissions p 1).2
        (replay_readable prefixPath p 1 (c.readable p hit)))))))
    · intro p hit
      rw [replay_writable leave,replay_writable digest.returnPath,replay_writable digest.multiply,
        replay_writable digest.wrapper,replay_writable d.edgePath,(h.path.permissions p 1).1,
        replay_writable prefixPath]
      exact c.writable p hit
  intro e he a access
  simp only [List.mem_append] at he
  rcases he with (((((((pre | jumpSHA) | hash) | transfer) | begin) | mul) | restore) | returning)
  · exact prior.borrowed_accesses c.permissions e pre a access
  · exact prefixPath.borrowed_accesses c.permissions e (List.mem_append_right _ jumpSHA) a access
  · exact h.path.borrowed_accesses _ (c.permissions.preserved childFrame.permissions) e hash a access
  · exact d.edgePath.borrowed_accesses (c.permissions.preserved hashedFrame.permissions) e transfer a access
  · exact digest.wrapper.borrowed_accesses (c.permissions.preserved entryFrame.permissions) e begin a access
  · exact digest.multiply.borrowed_accesses (c.permissions.preserved middleFrame.permissions) e mul a access
  · exact digest.returnPath.borrowed_accesses (c.permissions.preserved productFrame.permissions) e restore a access
  · exact leave.borrowed_accesses (c.permissions.preserved beforeFrame.permissions) e returning a access

theorem wide_call {image : Image} {base : Addr} (c : FullInvocation image base) (env : Ambient c outer) :
    ∃ out events, Trace c events ∧ WideExecution env events out ∧
      events.length ≤ instructionBound c.args ∧ OuterResult env out.1 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess c.toInvocation.scope (memoryEvent a) := by
  obtain ⟨workspace, head, path, built⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, edgeSHA, sha, hash⟩ := linked_hash built path
  obtain ⟨entry, mid, product, before, edge, start, body, tail, digest⟩ := linked_digest c built hash path
  obtain ⟨out, returned, epilogue, done⟩ := finish built hash digest path
  obtain ⟨actual, scheduled, result, footprint⟩ := compose_wide env path hash digest epilogue done
  obtain ⟨child, projection, native⟩ := digest.child
  have childCount : (start ++ body ++ tail).length = Crypto.Kzg.FrFromDigest.RISCV64.stepBound := by
    simp only [List.length_append, native.wrapper.event_count, native.multiply.event_count, native.returnPath.event_count,
      Crypto.Kzg.FrFromDigest.RISCV64.stepBound]
  have shape (sha : Bool) : (callArgs sha ++ [callOp image sha]).length = 3 := by cases sha <;> rfl
  have bound : ((head ++ edgeSHA) ++ sha ++ edge ++ start ++ body ++ tail ++ returned).length ≤
      instructionBound c.args := by
    simp only [List.length_append] at childCount ⊢
    rw [path.event_count, hash.wrapper.event_count, shape, hash.length, digest.edgePath.event_count, shape,
      epilogue.event_count]
    unfold instructionBound
    omega
  exact ⟨actual, _, ⟨workspace, inner, hashed, entry, mid, product, before, out, head, edgeSHA, sha, edge,
    start, body, tail, returned, path, built, hash, digest, epilogue, rfl⟩,
    ⟨inner, _, sha, edge, start, body, tail, returned, scheduled, rfl⟩, bound, result, footprint⟩

#print axioms wide_call
end Crypto.Kzg.CellChallenge.RISCV64
