import Proofs.Ed25519Sign.X86RootPipeline
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference.Ed25519SignRFC (reference)
open Crypto.SHA512Block.X86_64 (blockObservation)

theorem signature_second_byte (initial : Cpu) (valid : (signatureRegion initial).Valid) (i : Fin 32) :
    (regionSlice (signatureRegion initial) 32 32).Contains
      (initial.regs.get .rdx + BitVec.ofNat 64 32 + BitVec.ofNat 64 i.val) :=
  caller_region_contains_offset _
    (regionSlice_valid _ _ _ valid (by change 64 ≤ 64; decide)) _ i.isLt

theorem signature_first_byte (initial : Cpu) (valid : (signatureRegion initial).Valid) (i : Fin 32) :
    (firstHalf initial).Contains (initial.regs.get .rdx + BitVec.ofNat 64 0 + BitVec.ofNat 64 i.val) :=
  caller_region_contains_offset _
    (regionSlice_valid _ _ _ valid (by change 32 ≤ 64; decide)) _ i.isLt

theorem copyKeepsS {profile base scope initial s}
    (a : RootInput profile base scope initial)
    (keep : ∀ p, ¬(firstHalf initial).Contains p → (copiedR s).mem.read p = s.mem.read p) :
    signatureBlock initial (copiedR s) 32 = signatureBlock initial s 32 := by
  apply blockAt_agrees
  intro i
  apply keep
  intro hit
  exact regionSlices_disjoint _ 0 32 32 32 a.signature.extent (by decide)
    (by change 64 ≤ 64; decide) _ ⟨hit, signature_second_byte initial a.signature.extent i⟩

theorem pairedSerial {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) :
    ∃ u v, Nonempty (PairPath scope s t u v (limit a.message.bytes.size)) ∧ Returned s u ∧ Returned t v ∧
      signatureBlock s u 0 = encodedNonce a ∧ signatureBlock t v 0 = encodedNonce b ∧
      signatureBlock s u 32 = rfcS a ∧ signatureBlock t v 32 = rfcS b := by
  obtain ⟨u, v, ⟨p⟩, cu, cv, ru, rv, su, sv⟩ := throughScalars a b same
  obtain ⟨copyA, ca, keepA⟩ := cu.runCopy a p.left
  obtain ⟨copyB, cb, keepB⟩ := cv.runCopy b p.right
  let ev := copyEvents (base + 309#64) (s.regs.get .rsp - 536#64 + 64#64) (s.regs.get .rdx)
  let copies : PairPath scope u v (copiedR u) (copiedR v) 9 := ⟨ev, copyA,
    by simpa only [ev, same.stack, same.signature] using copyB, by change 9 ≤ 9; decide⟩
  let pc := p.append copies
  obtain ⟨retA, endA, countA, obsA, abiA, memA⟩ := ca.cursor.runReturn a pc.left ca.status
  obtain ⟨retB, endB, _, obsB, abiB, memB⟩ := cb.cursor.runReturn b pc.right cb.status
  have eq : retA = retB := by
    rw [obsA, obsB]
    exact restoredTrace (ca.cursor.pc.trans cb.cursor.pc.symm)
      (ca.cursor.sameStack cb.cursor same.stack) ca.cursor.live cb.cursor.live
  let final := pc.append (⟨retA, endA, eq.symm ▸ endB, countA.le⟩ :
    PairPath scope (copiedR u) (copiedR v) (returned (copiedR u)) (returned (copiedR v)) 8)
  have atLeast : 17 ≤ limit a.message.bytes.size := by unfold limit; omega
  refine ⟨_, _, ⟨final.weaken (by omega)⟩, abiA, abiB, ?_, ?_, ?_, ?_⟩
  · unfold signatureBlock; rw [memA]; exact ca.first.trans ru
  · unfold signatureBlock; rw [memB]; exact cb.first.trans rv
  · unfold signatureBlock; rw [memA]; exact (copyKeepsS a keepA).trans su
  · unfold signatureBlock; rw [memB]; exact (copyKeepsS b keepB).trans sv

def signatureBytes (initial s : Cpu) : Vector UInt8 64 :=
  signatureBlock initial s 0 ++ signatureBlock initial s 32

structure Result {profile base scope initial}
    (a : RootInput profile base scope initial) (s : Cpu) : Prop where
  live : s.ms = none
  stack : s.regs.get .rsp = initial.regs.get .rsp + 8#64
  pc : s.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  regs : ∀ i : Fin 6, s.regs.get (Crypto.X86_64.savedReg i) = initial.regs.get (Crypto.X86_64.savedReg i)
  platform : platformState s = platformState initial
  status : s.regs.get .rax = 0#64
  signature : ((s.regs.get .rax).toNat, signatureBytes initial s) = reference a.seed a.message.bytes
  frame : ∀ p, scope.protected p → ¬scope.exclusive p → s.mem.read p = initial.mem.read p

theorem scheduledResult {profile base scope initial s events}
    (a : RootInput profile base scope initial) (path : Replay scope initial events s)
    (abi : Returned initial s)
    (r : signatureBlock initial s 0 = encodedNonce a)
    (sum : signatureBlock initial s 32 = rfcS a)
    (env : Environment scope) (tick : Nat) :
    ∃ out, Schedule env tick initial events out ∧ Result a out := by
  obtain ⟨mem, run, kept⟩ := path.scheduled env tick initial.mem (fun _ _ => rfl)
  have first : signatureBlock initial {s with mem := mem} 0 = signatureBlock initial s 0 := by
    apply blockAt_agrees
    intro i
    exact (kept _ (.inr (a.signature.owns _ (regionSlice_inside _ 0 32 a.signature.extent
      (by change 32 ≤ 64; decide) _ (signature_first_byte initial a.signature.extent i)))))
  have second : signatureBlock initial {s with mem := mem} 32 = signatureBlock initial s 32 := by
    apply blockAt_agrees
    intro i
    exact (kept _ (.inr (a.signature.owns _ (regionSlice_inside _ 32 32 a.signature.extent
      (by change 64 ≤ 64; decide) _ (signature_second_byte initial a.signature.extent i)))))
  refine ⟨_, run, ⟨abi.live, abi.stack, abi.pc, abi.regs, run.platform, abi.status, ?_, ?_⟩⟩
  · change ((s.regs.get .rax).toNat, _) = _
    rw [abi.status, signatureBytes, first, second, r, sum]
    exact signature_composition a.seed a.message.bytes
  · intro p held stable
    exact (kept p held).trans (path.frame p stable)

theorem pairedSchedule {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b)
    (envA envB : Environment scope) (tickA tickB : Nat) :
    ∃ outA outB events, Schedule envA tickA s events outA ∧ Schedule envB tickB t events outB ∧
      Result a outA ∧ Result b outB ∧ events.length ≤ limit a.message.bytes.size ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) := by
  obtain ⟨u, v, ⟨p⟩, abiA, abiB, rA, rB, sumA, sumB⟩ := pairedSerial a b same
  obtain ⟨outA, runA, resultA⟩ := scheduledResult a p.left abiA rA sumA envA tickA
  obtain ⟨outB, runB, resultB⟩ := scheduledResult b p.right abiB rB sumB envB tickB
  exact ⟨outA, outB, p.events, runA, runB, resultA, resultB, p.bound, runA.accesses⟩

structure Invocation (profile : LinkProfile) (base : Val) where
  cpu : Cpu
  scope : BorrowScope
  input : RootInput profile base scope cpu

def Invocation.samePublic {profile base} (a b : Invocation profile base) : Prop :=
  ∃ h : a.scope = b.scope, PubliclyAgrees a.input (h.symm ▸ b.input)

def specification (profile : LinkProfile) : Crypto.HMACSHA256.BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation profile
  Environment := fun call => Environment call.scope
  Profile := fun _ => Unit
  scope := fun call => call.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result call := Result call.input
  stepBound call := limit call.input.message.bytes.size
  scheduled call env events out := Schedule env 0 call.cpu events out
  costed call env _ events out units :=
    Schedule env 0 call.cpu events out ∧ units = events.length ∧
      units ≤ limit call.input.message.bytes.size
  samePublic := Invocation.samePublic

private theorem complete (profile : LinkProfile) : (specification profile).Complete := by
  intro base call env
  have same : PubliclyAgrees call.input call.input := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨u, _, events, run, _, value, _, count, accesses⟩ :=
    pairedSchedule call.input call.input same env env 0 0
  exact ⟨u, events, run, count, value,
    fun e found _ one => (List.mem_singleton.mp one).symm ▸ accesses e found⟩

private theorem timing (profile : LinkProfile) : (specification profile).Timing := by
  intro base left right envA envB same _
  obtain ⟨s, sc, a⟩ := left
  obtain ⟨t, tc, b⟩ := right
  obtain ⟨sameScope, pub⟩ := same
  change sc = tc at sameScope
  subst tc
  obtain ⟨u, v, events, runA, runB, _, _, count, _⟩ := pairedSchedule a b pub envA envB 0 0
  have bound : events.length ≤ limit b.message.bytes.size := by
    rw [← pub.count]
    exact count
  exact ⟨u, v, events, events.length, ⟨runA, rfl, count⟩, ⟨runB, rfl, bound⟩⟩

namespace ed25519_sign

def requirements (profile : LinkProfile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) :=
  (specification profile).equal (complete profile) (timing profile) (fun _ => ()) (fun h => h.1)

#print axioms pairedSchedule
#print axioms equal

end ed25519_sign
end Crypto.Ed25519.Sign.X86_64
