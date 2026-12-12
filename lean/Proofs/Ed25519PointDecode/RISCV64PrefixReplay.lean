import Proofs.Ed25519PointDecode.RISCV64FieldValues

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.X25519.Add (fieldRegion)

structure FieldStageRun (base : Addr) (root : BorrowScope) (i : Fin candidateStages.size)
    (s out : CPU) (events : List (List Access)) : Prop where
  sail : BorrowedSailTrace root.protected s events out
  observed : StageTrace base i s events
  count : events.length ≤ fieldStageBound
  pc : out.pc = base + BitVec.ofNat 64 ((stageAt i).callPC + 4)
  sp : out.reg 2#5 = s.reg 2#5
  output : out.reg 8#5 = s.reg 8#5
  sign : out.reg 9#5 = s.reg 9#5
  value : let call := (stageAt i).call
    let entry := childEntry s i
    fieldAt out (destination entry call) =
      resultBytes call (fieldAt s (entry.reg 10#5)) (fieldAt s (entry.reg 11#5))
  keeps : ∀ p, ¬(fieldRegion (destination (childEntry s i) (stageAt i).call)).Contains p →
    ¬(powerScratch s).Contains p → out.mem.cells p = s.mem.cells p

theorem multiplyScratch_inside (s : CPU) (fit : 272 ≤ (s.reg 2#5).toNat) :
    ∀ p, (multiplyScratch s).Contains p → (powerScratch s).Contains p := by
  intro p there
  simp only [multiplyScratch, powerScratch, Region.Contains, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at there ⊢
  have top := (s.reg 2#5).isLt
  omega

set_option maxRecDepth 16000 in
theorem runAddPrefix {base : Addr} {root : BorrowScope} {s : CPU} {i : Fin candidateStages.size}
    (selected : (stageAt i).call = .add) (args : PrefixArguments base s i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (even : s.pc.toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions root s.mem)
    (rootRAM : ∀ p, root.protected p → RAMWindow p 1)
    (text : CallerText Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add) 170 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .add, 170⟩) :
    ∃ out events, FieldStageRun base root i s out events := by
  let child := addPrefixCall args selected text stackCode
  have childEven : (childBase base .add).toNat % 2 = 0 := by
    have h := args.childAligned .add selected
    omega
  obtain ⟨out, events, path, observed, count, result, _, returns, stack, output, sign, keeps⟩ :=
    addStageSail i selected pc even childEven code rights rootRAM child rfl text
  have value := addFieldValue args.memory result
  refine ⟨out, events, path, observed, count, returns, stack, output, sign, ?_, ?_⟩
  · dsimp only
    rw [selected]
    exact value
  · intro p dst _
    apply keeps p
    exact fun inside => dst (by simpa only [selected] using inside)

set_option maxRecDepth 16000 in
theorem runSubtractPrefix {base : Addr} {root : BorrowScope} {s : CPU} {i : Fin candidateStages.size}
    (selected : (stageAt i).call = .sub) (args : PrefixArguments base s i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (even : s.pc.toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions root s.mem)
    (rootRAM : ∀ p, root.protected p → RAMWindow p 1)
    (text : CallerText Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub) 200 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .sub, 200⟩) :
    ∃ out events, FieldStageRun base root i s out events := by
  let child := subPrefixCall args selected text stackCode
  have childEven : (childBase base .sub).toNat % 2 = 0 := by
    have h := args.childAligned .sub selected
    omega
  obtain ⟨out, events, path, observed, count, result, _, returns, stack, output, sign, keeps⟩ :=
    subtractStageSail i selected pc even childEven code rights rootRAM child rfl text
  have value := subtractFieldValue args.memory result
  refine ⟨out, events, path, observed, count, returns, stack, output, sign, ?_, ?_⟩
  · dsimp only
    rw [selected]
    exact value
  · intro p dst _
    apply keeps p
    exact fun inside => dst (by simpa only [selected] using inside)

set_option maxRecDepth 16000 in
theorem runFreezePrefix {base : Addr} {root : BorrowScope} {s : CPU} {i : Fin candidateStages.size}
    (selected : (stageAt i).call = .freeze) (args : PrefixArguments base s i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (even : s.pc.toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions root s.mem)
    (rootRAM : ∀ p, root.protected p → RAMWindow p 1)
    (text : CallerText Crypto.Ed25519.Freeze.riscvInstructions (childBase base .freeze) 186 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .freeze, 186⟩) :
    ∃ out events, FieldStageRun base root i s out events := by
  let child := freezePrefixCall args selected text stackCode
  have childEven : (childBase base .freeze).toNat % 2 = 0 := by
    have h := args.childAligned .freeze selected
    omega
  obtain ⟨out, events, path, observed, count, result, _, returns, stack, output, sign, keeps⟩ :=
    freezeStageSail i selected pc even childEven code rights rootRAM child rfl text
  have value := freezeFieldValue args.memory result
  refine ⟨out, events, path, observed, count, returns, stack, output, sign, ?_, ?_⟩
  · dsimp only
    rw [selected]
    exact value
  · intro p dst _
    apply keeps p
    exact fun inside => dst (by simpa only [selected] using inside)

set_option maxRecDepth 16000 in
theorem runMultiplyPrefix {base : Addr} {root : BorrowScope} {s : CPU} {i : Fin candidateStages.size}
    (localStage : LocalStage i) (selected : (stageAt i).call = .mul) (args : PrefixArguments base s i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (even : s.pc.toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions root s.mem)
    (rootRAM : ∀ p, root.protected p → RAMWindow p 1)
    (text : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .mul, 670⟩)
    (room : MultiplyScratch base s) (fit : 272 ≤ (s.reg 2#5).toNat) :
    ∃ out events, FieldStageRun base root i s out events := by
  let child := multiplyPrefixCall localStage pc args selected text stackCode room
  have childEven : (childBase base .mul).toNat % 2 = 0 := by
    have h := args.childAligned .mul selected
    omega
  obtain ⟨out, events, path, observed, count, result, _, returns, stack, output, sign, keeps⟩ :=
    multiplyStageSail i selected pc even childEven code rights rootRAM child rfl text
  have value := multiplyFieldValue args.memory result
  refine ⟨out, events, path, observed, count, returns, stack, output, sign, ?_, ?_⟩
  · dsimp only
    rw [selected]
    exact value
  · intro p dst scratch
    apply keeps p
    change ¬((fieldRegion (child.cpu.reg 12#5)).Contains p ∨
      (Crypto.Ed25519.FeMul.RISCV64.scratchRegion child.cpu).Contains p)
    intro inside
    rcases inside with target | localStack
    · exact dst (by simpa only [selected] using target)
    · have sp : child.cpu.reg 2#5 = s.reg 2#5 := args.sp
      have here : (multiplyScratch s).Contains p := by
        change (⟨child.cpu.reg 2#5 - 64#64, 64⟩ : Region).Contains p at localStack
        rwa [sp] at localStack
      exact scratch (multiplyScratch_inside s fit p here)


set_option maxRecDepth 16000 in
theorem runPowerPrefix {base : Addr} {root : BorrowScope} {s : CPU} {i : Fin candidateStages.size}
    (early : i.val < 18) (selected : (stageAt i).call = .pow) (args : PrefixArguments base s i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (even : s.pc.toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions root s.mem)
    (text : CallerText Crypto.Ed25519.FePow.RISCV64.instructions (childBase base .pow) 196 (childEntry s i))
    (mulText : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670 (childEntry s i))
    (room : PowerScratch base s)
    (inputRAM : RAMWindow ((childEntry s i).reg 10#5) 32)
    (exponentRAM : RAMWindow ((childEntry s i).reg 11#5) 32)
    (outputRAM : RAMWindow ((childEntry s i).reg 12#5) 32)
    (exponentFits : EthLib.Base.ByteOrder.ofLE (fieldAt (childEntry s i) ((childEntry s i).reg 11#5)) < 2^255)
    (inside : ∀ p, (Crypto.Ed25519.FePow.RISCV64.scope (childBase base .pow) (childEntry s i)).protected p →
      root.protected p) :
    ∃ out events, FieldStageRun base root i s out events := by
  let child := powerPrefixCall early pc args selected text mulText room inputRAM exponentRAM outputRAM exponentFits
  obtain ⟨out, events, path, observed, count, _, returns, _, stack, output, sign, exactBytes, keeps⟩ :=
    powerStageSail i selected pc even code rights child rfl inside
  refine ⟨out, events, path, observed, count, returns, stack, output, sign, ?_, ?_⟩
  · dsimp only
    rw [selected]
    have actual := exactBytes
    change fieldAt out ((childEntry s i).reg 12#5) =
      Crypto.Ed25519.FePow.foldedReference
        (fieldAt (childEntry s i) ((childEntry s i).reg 10#5))
        (fieldAt (childEntry s i) ((childEntry s i).reg 11#5)) at actual
    rw [fieldAt_memory args.memory, fieldAt_memory args.memory] at actual
    exact actual
  · intro p dst scratch
    apply keeps p
    change ¬((Crypto.Ed25519.FePow.RISCV64.stackRegion child.cpu).Contains p ∨
      (fieldRegion (child.cpu.reg 12#5)).Contains p)
    intro inside
    rcases inside with localStack | target
    · have sp : child.cpu.reg 2#5 = s.reg 2#5 := args.sp
      change (⟨child.cpu.reg 2#5 - 272#64, 272⟩ : Region).Contains p at localStack
      exact scratch (by simpa only [sp] using localStack)
    · exact dst (by simpa only [selected] using target)

end Crypto.Ed25519.PointDecode.RISCV64
