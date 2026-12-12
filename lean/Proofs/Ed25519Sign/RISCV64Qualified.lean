import Proofs.Ed25519Sign.RISCV64ScalarValue
import Proofs.Ed25519Sign.RISCV64CopyValue
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.HMACSHA256 (BorrowedNative regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference.Ed25519SignRFC (Signature reference)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Invocation (base : Addr) where
  cpu : CPU
  scope : BorrowScope
  layout : RootLayout base cpu scope
  pc : cpu.pc = base
  seed : SeedInput base cpu
  points : PointInputs base cpu scope
  hashes : HashInputs base cpu scope
  scalars : ScalarInputs base cpu scope
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  seed : a.cpu.reg 10#5 = b.cpu.reg 10#5
  message : a.cpu.reg 11#5 = b.cpu.reg 11#5
  signature : a.cpu.reg 12#5 = b.cpu.reg 12#5
  offset : a.hashes.hash.message.offset = b.hashes.hash.message.offset
  count : a.hashes.hash.message.bytes.size = b.hashes.hash.message.bytes.size

structure Invocation.Env {base : Addr} (call : Invocation base) where
  ambient : Environment call.scope
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

def Invocation.Env.entry {base : Addr} {call : Invocation base} (env : call.Env) :
    Entry base call.cpu call.scope :=
  ⟨call.layout, call.pc, env.machine, env.board, env.initial⟩

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  signature : BytesAt out (call.cpu.reg 12#5) (reference call.seed.seed call.hashes.hash.message.bytes).2
  status : out.reg 10#5 = BitVec.ofNat 64 (reference call.seed.seed call.hashes.hash.message.bytes).1
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : PlatformPreserved call.cpu out
  frame : ∀ p, call.scope.protected p → ¬(rootFrame call.cpu).Contains p → ¬(signatureRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p
  permissions : ∀ p, call.scope.protected p → out.mem.perm p = call.cpu.mem.perm p

def limit (count : Nat) : Nat := 40000 * count + 6100000

private theorem finish {base root scope} {entry : Entry base root scope} {env tick prior m s seed bytes}
    (pre : Progress entry env tick prior m s) (ready : SignatureReady base root s seed bytes)
    (even : (root.reg 1#5).toNat % 2 = 0) :
    ∃ next out tail, Progress entry env tick (prior ++ tail) next out ∧
      out.pc = root.reg 1#5 ∧ out.reg 2#5 = root.reg 2#5 ∧
      out.reg 10#5 = BitVec.ofNat 64 (reference seed bytes).1 ∧
      BytesAt out (root.reg 12#5) (reference seed bytes).2 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = root.reg (frameSlot i.val).register) ∧
      PlatformPreserved s out ∧
      tail = observePolyCode Segment.copySignature.code s ++
        observePolyCode restore (s.put 2#5 (root.reg 2#5 - 592#64) |>.advance 26) := by
  obtain ⟨next, mid, ran, pc, sp, zero, bytesKept, copyPlatform⟩ := copyRun pre ready.cursor
  have output := copiedValues entry.layout ready.cursor ready.encodedNonce ready.scalar bytesKept
  have saved : Saved root mid := ready.saved.kept entry.layout output.2 (by
    intro p src hit
    apply entry.layout.signatureApart p
    exact ⟨regionSlice_inside (signatureRegion root) 0 32 entry.layout.wrapper.signature.ram.noWrap
      (by change 0 + 32 ≤ 64; decide) p hit,
      regionSlice_inside (rootFrame root) 1840 104 entry.layout.expand.stack.noWrap
        (by change 1840 + 104 ≤ 1952; decide) p src⟩)
  obtain ⟨final, out, executed, returns, stack, status, restored, platform, frame⟩ :=
    restoreRun ran pc sp saved zero even
  have referenceValue : (0, noncePoint seed bytes ++ signatureScalar seed bytes) = reference seed bytes :=
    signature_composition seed bytes
  have value : BytesAt out (root.reg 12#5) (noncePoint seed bytes ++ signatureScalar seed bytes) := by
    intro i
    have atByte := caller_region_contains_offset (signatureRegion root)
      entry.layout.wrapper.signature.ram.noWrap i.val i.isLt
    exact (frame _ (.inr (entry.layout.wrapper.signatureOwned _ atByte))).trans (output.1 i)
  have serialPC : (s.put 2#5 (root.reg 2#5 - 592#64) |>.advance 26).pc = base + 226#64 := by
    change s.pc + 26#64 = base + 226#64
    rw [ready.cursor.pc, BitVec.add_assoc]
    rfl
  have serialSP : (s.put 2#5 (root.reg 2#5 - 592#64) |>.advance 26).reg 2#5 = root.reg 2#5 - 592#64 := by
    simp [Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
  have trace := restoreTrace (pc.trans serialPC.symm) (sp.trans serialSP.symm)
  refine ⟨final, out, _, ?_, returns, stack, ?_, ?_, restored, copyPlatform.trans platform, rfl⟩
  · simpa only [← trace, ← List.append_assoc] using executed
  · rw [← referenceValue]; exact status
  · rw [← referenceValue]; exact value

def execution {base : Addr} (call : Invocation base) (env : call.Env)
    (events : List (List Access)) (out : CPU × Machine) : Prop :=
  Run env.ambient 0 env.machine call.cpu events out.2 out.1 ∧
  StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
  readGpr out.2 3 = readGpr env.machine 3 ∧ readGpr out.2 4 = readGpr env.machine 4

theorem pairedSchedule {base : Addr} (a b : Invocation base) (same : a.PubliclyAgrees b)
    (ea : a.Env) (eb : b.Env) :
    ∃ outA outB events, execution a ea events outA ∧ execution b eb events outB ∧
      Result a outA.1 ∧ Result b outB.1 ∧ events.length ≤ limit a.hashes.hash.message.bytes.size ∧
      Owned a.scope events ∧ Owned b.scope events := by
  obtain ⟨_, _, _, _, _, expandA, expandB, seedA, seedB, first⟩ :=
    pairedExpand ea.entry eb.entry a.seed b.seed same.stack same.seed ea.ambient eb.ambient 0
  obtain ⟨_, _, _, _, _, nonceA, nonceB, readyA, readyB, second⟩ :=
    pairedNonce expandA expandB seedA seedB a.points b.points a.hashes b.hashes
      same.stack same.message same.offset same.count
  obtain ⟨_, _, _, _, _, chalA, chalB, dataA, dataB, third⟩ :=
    pairedChallenge nonceA nonceB a.points b.points a.hashes b.hashes readyA readyB
      same.stack same.message same.offset same.count
  obtain ⟨_, _, s, t, _, stateA, stateB, sigA, sigB, fourth⟩ :=
    pairedScalarValue chalA chalB dataA dataB a.scalars b.scalars same.stack same.signature
  obtain ⟨m, u, tail, runA, pcA, spA, zeroA, resA, saveA, platA, eqA⟩ := finish stateA sigA a.returnAligned
  obtain ⟨n, v, tailB, runB, pcB, spB, zeroB, resB, saveB, platB, eqB⟩ := finish stateB sigB b.returnAligned
  have shape : tail = tailB := by
    rw [eqA, eqB, copyTrace (sigA.cursor.pc.trans sigB.cursor.pc.symm)
      (sigA.cursor.stack.trans (by rw [same.stack, ← sigB.cursor.stack])) (sigA.cursor.signature.trans
      (same.signature.trans sigB.cursor.signature.symm))]
    congr 1
    apply restoreTrace
    · exact congrArg (· + 26#64) (sigA.cursor.pc.trans sigB.cursor.pc.symm)
    · simp [Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, same.stack]
  have runB' := shape.symm ▸ runB
  have all := ((first.append second).append third).append fourth
  have check {call : Invocation base} {env : call.Env} {events m cpu}
      (ran : Progress env.entry env.ambient 0 events m cpu) (plat : PlatformPreserved call.cpu cpu) :
      execution call env events (cpu, m) :=
    ⟨ran.ran, ran.state, ran.system,
      (ran.state.regs.gprs 3).trans ((congrArg some (plat 3 (.inl rfl))).trans (env.initial.regs.gprs 3).symm),
      (ran.state.regs.gprs 4).trans ((congrArg some (plat 4 (.inr rfl))).trans (env.initial.regs.gprs 4).symm)⟩
  have exterior {call : Invocation base} {env : call.Env} {events m cpu}
      (ran : Progress env.entry env.ambient 0 events m cpu) (p : Addr) (owned : call.scope.protected p)
      (stack : ¬(rootFrame call.cpu).Contains p) (sig : ¬(signatureRegion call.cpu).Contains p) :
      cpu.mem.cells p = call.cpu.mem.cells p := by
    apply ran.ran.keepsCell owned
    intro e seen access hit wrote
    rcases call.layout.frameWrites p ((ran.owned e seen access hit).2.1 p wrote) with a | b
    · exact stack a
    · exact sig b
  have platformA := all.platformA.trans platA
  have platformB := all.platformB.trans platB
  refine ⟨(u, m), (v, n), _, check runA platformA, check runB' platformB,
    ⟨resA, zeroA, pcA, spA, saveA, platformA, exterior runA, fun _ held => runA.ran.keepsPermissions held⟩,
    ⟨resB, zeroB, pcB, spB, saveB, platformB, exterior runB', fun _ held => runB'.ran.keepsPermissions held⟩,
    ?_, runA.owned, runB'.owned⟩
  have steps := all.bound
  have exitCount : tail.length = 24 := by
    rw [eqA, List.length_append, observePolyCode_length, observePolyCode_length]
    decide +kernel
  simp only [List.length_append] at steps ⊢
  unfold limit
  omega

def specification : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope call := call.scope
  accesses := List.map memoryEvent
  environmentAccess env tick state := env.ambient.event tick state.1
  permittedEnvironment env tick state := env.ambient.permitted tick state.1
  result call state := Result call state.1
  stepBound call := limit call.hashes.hash.message.bytes.size
  scheduled := execution
  costed call env _ events out units := execution call env events out ∧ units = events.length ∧
    units ≤ limit call.hashes.hash.message.bytes.size
  samePublic := Invocation.PubliclyAgrees

private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨out, _, events, executed, _, result, _, count, owned, _⟩ :=
    pairedSchedule call call ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ env env
  refine ⟨out, events, executed, count, result, ?_⟩
  intro e seen access used
  obtain ⟨native, hit, rfl⟩ := List.mem_map.mp used
  exact owned e seen native hit

private theorem timing : specification.Timing := by
  intro base a b ea eb same _
  obtain ⟨u, v, events, runA, runB, _, _, count, _, _⟩ := pairedSchedule a b same ea eb
  exact ⟨u, v, events, events.length, ⟨runA, rfl, count⟩, ⟨runB, rfl, same.count ▸ count⟩⟩

namespace ed25519_sign

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

#print axioms pairedSchedule
#print axioms equal

end ed25519_sign
end Crypto.Ed25519.Sign.RISCV64
