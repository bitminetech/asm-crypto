import Proofs.Ed25519PointDecode.RISCV64OutputValues

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside alignedOffset)
open PointEncode (Encoding)

def multiplyTStage : Fin candidateStages.size := ⟨22, by decide⟩
def tArea (s : CPU) : Region := slice (resultArea s) 96 32

structure OutputPlacement (base : Addr) (s : CPU) : Prop where
  valid : (resultArea s).Valid
  aligned : (s.reg 8#5).toNat % 8 = 0
  writable : ∀ p, (resultArea s).Contains p → s.mem.canWrite p 1 = true
  stack : (⟨s.reg 2#5, 352⟩ : Region).Disjoint (resultArea s)
  scratch : (powerScratch s).Disjoint (resultArea s)
  code : (resultArea s).Disjoint ⟨childBase base .mul, 670⟩

theorem tArea_valid {s : CPU} (valid : (resultArea s).Valid) : (tArea s).Valid :=
  slice_valid valid (by change 96 + 32 ≤ 128; decide) (by decide)

theorem tArea_inside {s : CPU} (valid : (resultArea s).Valid) (p : Addr) :
    (tArea s).Contains p → (resultArea s).Contains p :=
  slice_inside valid (by change 96 + 32 ≤ 128; decide) (by decide) p

set_option maxRecDepth 16000 in
def multiplyTCall {base : Addr} {root : BorrowScope} {s : CPU}
    (ctx : PrefixContext base root s) (place : OutputPlacement base s)
    (pc : s.pc = base + 540#64) :
    Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation (childBase base .mul) := by
  let i := multiplyTStage
  let entered := childEntry s i
  have site : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC := pc
  have args := stage_argument_effect base i s site
  have bindings := stage_input_binding base s i site
  have left : entered.reg 10#5 = (localField s 96).base := bindings.1
  have right : entered.reg 11#5 = (localField s 0).base := bindings.2.1
  have out : entered.reg 12#5 = (tArea s).base := bindings.2.2 (by decide)
  have fieldL : fieldRegion (Crypto.Ed25519.FeMul.RISCV64.leftAddr entered) = fieldRegion (Argument.address base s (.stack 96)) :=
    congrArg fieldRegion left
  have fieldR : fieldRegion (Crypto.Ed25519.FeMul.RISCV64.rightAddr entered) = fieldRegion (Argument.address base s (.stack 0)) :=
    congrArg fieldRegion right
  have fieldOut : fieldRegion (Crypto.Ed25519.FeMul.RISCV64.resultAddr entered) = tArea s :=
    congrArg fieldRegion out
  have leftSlot := ctx.placement.localSlots (arg := .stack 96) (by decide)
  have rightSlot := ctx.placement.localSlots (arg := .stack 0) (by decide)
  have land : entered.pc = childBase base .mul := args.pc
  have returnOK : (entered.reg 1#5).toNat % 2 = 0 := by
    have link : entered.reg 1#5 = base + 552#64 := args.link
    rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have h := ctx.placement.baseAligned
    change (base.toNat + 552) % 2 = 0
    omega
  have separate p (h : (tArea s).Contains p) (q : (⟨s.reg 2#5, 352⟩ : Region).Contains p) : False :=
    place.stack p ⟨q, tArea_inside place.valid p h⟩
  have scratch : Crypto.Ed25519.FeMul.RISCV64.scratchRegion entered = multiplyScratch s := by
    change (⟨entered.reg 2#5 - 64#64, 64⟩ : Region) = _
    rw [show entered.reg 2#5 = _ from args.stack]
    rfl
  have memory : entered.mem = s.mem := args.memory
  have text := ctx.multiplication
  exact {
    cpu := entered
    pc := land
    code := by
      intro j h
      change UInt8.ofBitVec (entered.mem.read8 (childBase base .mul + BitVec.ofNat 64 j)) = _
      rw [memory]
      exact text.loaded j h
    baseAligned := alignedOffset _ _ ctx.placement.baseAligned (by decide)
    stackAligned := args.stack.symm ▸ ctx.placement.stackAligned
    resultAligned := by
      change (entered.reg 12#5).toNat % 8 = 0
      rw [out]
      exact alignedOffset _ 96#64 place.aligned (by decide)
    leftAligned := by
      change (entered.reg 10#5).toNat % 8 = 0
      rw [left]
      exact leftSlot.2.1
    rightAligned := by
      change (entered.reg 11#5).toNat % 8 = 0
      rw [right]
      exact rightSlot.2.1
    returnAligned := returnOK
    codeExtent := text.ram.noWrap
    resultExtent := fieldOut.symm ▸ tArea_valid place.valid
    leftExtent := fieldL.symm ▸ leftSlot.1
    rightExtent := fieldR.symm ▸ rightSlot.1
    separateLeft := by
      intro p hit
      exact separate p (fieldOut ▸ hit.1) (leftSlot.2.2 p (fieldL ▸ hit.2)).1
    separateRight := by
      intro p hit
      exact separate p (fieldOut ▸ hit.1) (rightSlot.2.2 p (fieldR ▸ hit.2)).1
    separateCode := by
      intro p hit
      exact place.code p ⟨tArea_inside place.valid p (fieldOut ▸ hit.1), hit.2⟩
    executable := memory.symm ▸ text.exec
    writable := fun p h => memory.symm ▸ place.writable p (tArea_inside place.valid p (fieldOut ▸ h))
    leftReadable := fun p h => memory.symm ▸ (leftSlot.2.2 p (fieldL ▸ h)).2.1
    rightReadable := fun p h => memory.symm ▸ (rightSlot.2.2 p (fieldR ▸ h)).2.1
    scratchExtent := scratch.symm ▸ ctx.mulScratch.valid
    scratchLeft := fieldL.symm ▸ scratch.symm ▸ ctx.mulScratch.left (.stack 96) (by decide)
    scratchRight := fieldR.symm ▸ scratch.symm ▸ ctx.mulScratch.left (.stack 0) (by decide)
    scratchOutput := by
      intro p hit
      exact place.scratch p ⟨multiplyScratch_inside s ctx.powScratch.extent p (scratch ▸ hit.1),
        tArea_inside place.valid p (fieldOut ▸ hit.2)⟩
    scratchCode := scratch.symm ▸ ctx.mulScratch.code
    scratchReadable := fun p h => memory.symm ▸ ctx.mulScratch.read p (scratch ▸ h)
    scratchWritable := fun p h => memory.symm ▸ ctx.mulScratch.write p (scratch ▸ h) }


theorem OutputPlacement.follow {base : Addr} {s out : CPU} {root : BorrowScope}
    {events : List (List Access)} (place : OutputPlacement base s)
    (path : BorrowedSailTrace root.protected s events out)
    (sp : out.reg 2#5 = s.reg 2#5) (result : out.reg 8#5 = s.reg 8#5) :
    OutputPlacement base out := by
  have address : resultArea out = resultArea s := by simp only [resultArea, result]
  have nested : powerScratch out = powerScratch s := by simp only [powerScratch, sp]
  exact ⟨address.symm ▸ place.valid, result.symm ▸ place.aligned, fun p h =>
    (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.permissions _ p 1).trans (place.writable p (address ▸ h)),
    (by rw [sp, address]; exact place.stack), (by rw [nested, address]; exact place.scratch), address.symm ▸ place.code⟩

set_option maxRecDepth 16000 in
theorem multiplyTSail {base : Addr} {root : BorrowScope} {s : CPU} {x y : Encoding}
    (ctx : PrefixContext base root s) (place : OutputPlacement base s) (pc : s.pc = base + 540#64)
    (abscissa : fieldAt s (localField s 96).base = x) (ordinate : fieldAt s (localField s 0).base = y) :
    ∃ out events, BorrowedSailTrace root.protected s events out ∧ events.length ≤ fieldStageBound ∧
      out.pc = base + 552#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      fieldAt out (tArea s).base = mul x y ∧
      (∀ p, ¬(tArea s).Contains p → ¬(powerScratch s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      StageTrace base multiplyTStage s events := by
  let i := multiplyTStage
  have site : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC := pc
  have args := stage_argument_effect base i s site
  have bind := stage_input_binding base s i site
  let child := multiplyTCall ctx place pc
  have entered : child.cpu = childEntry s i := rfl
  have mem : child.cpu.mem = s.mem := args.memory
  have text : Crypto.Ed25519.PublicKey.RISCV64.CallerText Crypto.Ed25519.FeMul.RISCV64.instructions
      (childBase base .mul) 670 child.cpu := by
    have text := ctx.multiplication
    refine ⟨?_, text.ram, ?_, text.length⟩
    · intro j h
      change UInt8.ofBitVec (child.cpu.mem.read8 (childBase base .mul + BitVec.ofNat 64 j)) = _
      rw [mem]
      exact text.loaded j h
    · rw [mem]
      exact text.exec
  have childEven : (childBase base .mul).toNat % 2 = 0 := by have h := child.baseAligned; omega
  obtain ⟨out, events, path, observed, count, result, _, exit, sp, output, sign, keeps⟩ :=
    multiplyStageSail i rfl site (stagePC_even ctx.placement.baseAligned site) childEven
      ctx.wrapper ctx.rights ctx.rootRAM child entered text
  have l : child.cpu.reg 10#5 = (localField s 96).base := bind.1
  have r : child.cpu.reg 11#5 = (localField s 0).base := bind.2.1
  have t : child.cpu.reg 12#5 = (tArea s).base := bind.2.2 (by decide)
  have value := multiplyFieldValue mem result
  rw [l, r, t, abscissa, ordinate] at value
  refine ⟨out, events, path, count, exit, sp, output, sign, value, ?_, observed⟩
  intro p outsideT outsideScratch
  apply keeps
  show ¬((fieldRegion (child.cpu.reg 12#5)).Contains p ∨
    (Crypto.Ed25519.FeMul.RISCV64.scratchRegion child.cpu).Contains p)
  intro hit
  rcases hit with atT | atScratch
  · exact outsideT (by simpa only [t] using atT)
  · have stack : child.cpu.reg 2#5 = s.reg 2#5 := args.stack
    change (⟨child.cpu.reg 2#5 - 64#64, 64⟩ : Region).Contains p at atScratch
    rw [stack] at atScratch
    exact outsideScratch (multiplyScratch_inside s ctx.powScratch.extent p atScratch)

end Crypto.Ed25519.PointDecode.RISCV64
