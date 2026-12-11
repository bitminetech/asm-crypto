import Proofs.Ed25519PointEncode.ARM64PairedInputs

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents enteredState)
open Crypto.Poly1305.ARM64 (Replay subImm)
open Crypto.ChaCha20.ARM64 (execute)

private theorem restrictPublic {base : Word} {a b : Crypto.Ed25519.FePow.ARM64.Call base}
    (same : Crypto.Ed25519.FePow.ARM64.SamePublic a b) :
    Crypto.Ed25519.FePow.ARM64.SamePublic a.restrict b.restrict := by
  refine ⟨same.stack, same.source, same.expAddress, ?_, same.destination, same.link⟩
  change fieldAt (Crypto.BlsFp12Mul.ARM64.view _ a.cpu) (Crypto.Ed25519.FePow.ARM64.exponentArea a.cpu).base =
    fieldAt (Crypto.BlsFp12Mul.ARM64.view _ b.cpu) (Crypto.Ed25519.FePow.ARM64.exponentArea b.cpu).base
  simpa only [fieldAt, Crypto.X25519.Add.ARM64.readWords, view_mem, restricted_read64] using same.expBytes

theorem powerSmallPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d) :
    let a := (childPower c).restrict
    let b := (childPower d).restrict
    Crypto.Ed25519.FePow.ARM64.Paired (powerRegion base).base a.cpu b.cpu
      (Crypto.Ed25519.FePow.ARM64.returned (Crypto.Ed25519.FePow.ARM64.finished a))
      (Crypto.Ed25519.FePow.ARM64.returned (Crypto.Ed25519.FePow.ARM64.finished b)) :=
  Crypto.Ed25519.FePow.ARM64.whole_public (restrictPublic (powerPublic sameInputs))

private theorem purePowerArgs (op : Instr) (used : op ∈ powerArgs) (s : State) :
    dataAccesses op s = [] ∧ (execute op s).pc = s.pc + 4#64 ∧ (execute op s).sp = s.sp := by
  simp only [powerArgs, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem prologueEventsPublic {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d) :
    decodedEvents prologue c.cpu = decodedEvents prologue d.cpu := by
  rw [encoderSaveObserved c, encoderSaveObserved d, sameInputs.stack]
  congr 2
  exact sp_immediate_observation_eq .SUB 96#12 false _ _
    (by change c.cpu.pc + 28#64 = d.cpu.pc + 28#64; rw [c.entry, d.entry])
    (by change c.cpu.sp - 96#64 = d.cpu.sp - 96#64; rw [sameInputs.stack])

theorem powerArgsEventsPublic {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d) :
    decodedEvents powerArgs (saved c.cpu) = decodedEvents powerArgs (saved d.cpu) := by
  obtain ⟨_, _, _, _, _, cpc, _⟩ := wrapperPowerParts c
  obtain ⟨_, _, _, _, _, dpc, _⟩ := wrapperPowerParts d
  have savedStack (inv : Invocation base) : (saved inv.cpu).sp = inv.cpu.sp - 192#64 := by
    rw [inv.saved_effect]
    change inv.cpu.sp - 96#64 - 96#64 = inv.cpu.sp - 192#64
    bv_omega
  exact quietTracePublic (cpc.trans dpc.symm) (by rw [savedStack, savedStack, sameInputs.stack])
    (fun op found s => (purePowerArgs op found s).1) (fun op found s => (purePowerArgs op found s).2)

open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary stationary_serial)

theorem powerNativePaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    (tick : Nat) :
    ∃ outC outD seen, NativePath base (stationary (borrow base c.cpu)) tick (powerEntry c.cpu) seen outC ∧
      NativePath base (stationary (borrow base d.cpu)) tick (powerEntry d.cpu) seen outD ∧
      FieldTail c outC .multiplyX ∧ FieldTail d outD .multiplyX ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) ∧
      SameCellsOn (saveRegion c.cpu).Contains outC.mem (powerEntry c.cpu).mem ∧
      SameCellsOn (saveRegion d.cpu).Contains outD.mem (powerEntry d.cpu).mem := by
  obtain ⟨seen, witnessC, witnessD⟩ := powerSmallPaired sameInputs
  have smallC := Crypto.Ed25519.FePow.ARM64.serial_result (childPower c).restrict
  have smallD := Crypto.Ed25519.FePow.ARM64.serial_result (childPower d).restrict
  obtain ⟨outC, runC, resultC, frameC, accessC⟩ := realizePowerInBorrow (childPower c)
    (stationary (borrow base c.cpu)) 0 (powerScopeInside c).1 (powerScopeInside c).2 smallC witnessC
  obtain ⟨outD, runD, resultD, frameD, accessD⟩ := realizePowerInBorrow (childPower d)
    (stationary (borrow base d.cpu)) 0 (powerScopeInside d).1 (powerScopeInside d).2 smallD witnessD
  have nativeC := NativePath.fromSerial powerPrograms (stationary_serial runC resultC.active) accessC tick
  have nativeD := NativePath.fromSerial powerPrograms (stationary_serial runD resultD.active) accessD tick
  obtain ⟨tailC, _, savedC⟩ := powerTail_from c runC resultC frameC
  obtain ⟨tailD, _, savedD⟩ := powerTail_from d runD resultD frameD
  exact ⟨outC, outD, seen, nativeC, nativeD, tailC, tailD, accessC, accessD, savedC, savedD⟩

end Crypto.Ed25519.PointEncode.ARM64
