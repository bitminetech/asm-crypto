import Proofs.HKDFSHA256.X86ExpandResources
import Proofs.HKDFSHA256.X86ExpandCalls
import Proofs.HMACSHA256.X86FinishResources

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Baseline Crypto.Reference
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.X86_64 (routineAddress finish shaAddress LinkedExecution FinishResources FinishFetchAuthority
  finishInput finishKey finishMac finishWorkspace finishReturn)

set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

structure FinishArguments (base : Val) (s ready : Cpu) (b : ExpandBuffers) : Prop where
  input : (expandFinishState base ready).regs.get .rdi = b.scratch.base + 8#64
  key : (expandFinishState base ready).regs.get .rsi = localStack s
  output : (expandFinishState base ready).regs.get .rdx = localStack s + 64#64
  sp : (expandFinishState base ready).regs.get .rsp = localStack s - 8#64
  memory : (expandFinishState base ready).mem = ready.mem.writeSize .q (localStack s - 8#64)
    (routineAddress base expand + 0x199#64)
  live : (expandFinishState base ready).ms = none
  df : (expandFinishState base ready).flags.df = false

theorem finish_arguments {base s ready b} (scratch : ready.regs.get .r12 = b.scratch.base)
    (sp : ready.regs.get .rsp = localStack s) (live : ready.ms = none) (df : ready.flags.df = false) :
    FinishArguments base s ready b := by
  constructor <;> simp (config := {decide := true}) only [expandFinishState, Cpu.setRip, Cpu.push, Cpu.setReg,
    Cpu.writeMem, Size.bytes, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same, scratch, sp, live, df] <;> rfl

theorem FinishArguments.link {base s ready b} (args : FinishArguments base s ready b) :
    (expandFinishState base ready).mem.readSize .q ((expandFinishState base ready).regs.get .rsp) =
      routineAddress base expand + 0x199#64 := by
  rw [args.memory, args.sp]
  exact read64_write64 _ _ _

theorem FinishArguments.work {base s ready b au prk info len} (args : FinishArguments base s ready b)
    (c : ExpandCall base au s b prk info len) :
    finishWorkspace (expandFinishState base ready) = regionSlice b.stack 0 696 := by
  rw [c.stack_slice 0 696 (by decide)]
  unfold finishWorkspace
  rw [args.sp, localStack, BitVec.sub_sub, BitVec.sub_sub]
  rfl

theorem FinishArguments.digest {base s ready b au prk info len} (args : FinishArguments base s ready b)
    (c : ExpandCall base au s b prk info len) :
    finishMac (expandFinishState base ready) = regionSlice b.stack 768 32 := by
  rw [c.stack_slice 768 32 (by decide)]
  unfold finishMac
  rw [args.output]
  have eq : localStack s + 64#64 = s.regs.get .rsp - 88#64 := by
    simp only [localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [eq]

theorem FinishArguments.savedKey {base s ready b au prk info len} (args : FinishArguments base s ready b)
    (c : ExpandCall base au s b prk info len) :
    finishKey (expandFinishState base ready) = regionSlice b.stack 704 64 := by
  rw [c.stack_slice 704 64 (by decide)]
  simp only [finishKey, args.key, localStack]

theorem FinishArguments.slot {base s ready b au prk info len} (args : FinishArguments base s ready b)
    (c : ExpandCall base au s b prk info len) :
    finishReturn (expandFinishState base ready) = regionSlice b.stack 696 8 := by
  rw [c.call_slot]
  simp only [finishReturn, args.sp]

theorem ExpandCall.finish_canonical {base au s b prk info len} (c : ExpandCall base au s b prk info len)
    (off : Nat) (fits : off < finish.image.size) : canonical (routineAddress base finish + BitVec.ofNat 64 off) = true := by
  have on := caller_region_contains_offset _ c.finishValid off fits
  exact c.canonicalBuffers _ (.inl (.inl (.inr (.inr (.inl on)))))

theorem ExpandCall.finish_target {base au s b prk info len} (c : ExpandCall base au s b prk info len) :
    canonical (routineAddress base finish) = true := by
  simpa only [BitVec.add_zero] using c.finish_canonical 0 (by decide +kernel)

theorem ExpandCall.finish_resources {base au s b prk info len ready} (c : ExpandCall base au s b prk info len)
    (args : FinishArguments base s ready b) : FinishResources base (expandFinishState base ready) (b.scratch.bytes - 8) au := by
  let called := expandFinishState base ready
  let cap := b.scratch.bytes - 8
  let scratch := regionSlice b.scratch 8 cap
  have work := args.work c
  have key := args.savedKey c
  have digest := args.digest c
  have slot := args.slot c
  have origin : finishInput called cap = scratch := by
    unfold finishInput scratch regionSlice
    rw [show called.regs.get .rdi = _ from args.input]
  have scratchFits : 8 + cap ≤ b.scratch.bytes := by
    have h := c.data.scratchMin
    omega
  have inside (p : Val) (h : (finishInput called cap).Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch scratchFits p (by rwa [origin] at h)
  have workIn (p : Val) (h : (finishWorkspace called).Contains p) : b.stack.Contains p :=
    c.stack_inside 0 696 (by decide) (work ▸ h)
  have macIn (p : Val) (h : (finishMac called).Contains p) : b.stack.Contains p :=
    c.stack_inside 768 32 (by decide) (digest ▸ h)
  have keyIn (p : Val) (h : (finishKey called).Contains p) : b.stack.Contains p :=
    c.stack_inside 704 64 (by decide) (key ▸ h)
  have stackSha := c.code_stack_disjoint (r := imageRegion (shaAddress base))
    (fun _ h => .inr (.inr (.inr h)))
  have spSize := c.local_below
  have spAlign := c.local_aligned
  have returnSize := frame_base_end (localStack s) 8 (by omega)
  change (localStack s - 8#64).toNat + 8 = (localStack s).toNat at returnSize
  have disjoint (r n q m : Nat) (first : r + n ≤ q) (second : q + m ≤ 864) :
      (regionSlice b.stack r n).Disjoint (regionSlice b.stack q m) :=
    regionSlices_disjoint _ _ _ _ _ c.valid.stack first (c.stack_bytes.symm ▸ second)
  refine {
    available := by rw [args.sp]; omega
    aligned := by rw [args.sp]; omega
    inputAligned := by
      rw [args.input, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.scratchAligned]
      decide
    inputValid := origin.symm ▸ regionSlice_valid _ _ _ c.valid.scratch scratchFits
    keyValid := key.symm ▸ c.slice_valid 704 64 (by decide)
    macValid := digest.symm ▸ c.slice_valid 768 32 (by decide)
    imageValid := c.shaValid
    returnValid := slot.symm ▸ c.slice_valid 696 8 (by decide)
    stackInput := fun p h => c.valid.stackScratch p ⟨workIn p h.1, inside p h.2⟩
    stackKey := by rw [work, key]; exact disjoint _ _ _ _ (by decide) (by decide)
    stackMac := by rw [work, digest]; exact disjoint _ _ _ _ (by decide) (by decide)
    stackImage := fun p h => stackSha p ⟨workIn p h.1, h.2⟩
    returnMac := by rw [slot, digest]; exact disjoint _ _ _ _ (by decide) (by decide)
    macInput := fun p h => c.valid.stackScratch p ⟨macIn p h.1, inside p h.2⟩
    macKey := by
      rw [digest, key]
      exact fun p h => disjoint 704 64 768 32 (by decide) (by decide) p ⟨h.2, h.1⟩
    macImage := fun p h => stackSha p ⟨macIn p h.1, h.2⟩
    inputCanonical := fun p h => c.canonicalBuffers p (.inr (.inl (inside p h)))
    keyCanonical := fun p h => c.stack_canonical (keyIn p h)
    macCanonical := fun p h => c.stack_canonical (macIn p h)
    stackCanonical := fun p h => c.stack_canonical (workIn p h)
    codeCanonical := fun _ h => c.sha_canonical h
    returnCanonical := by rw [args.link]; exact (c.text 0x199 (by decide +kernel)).1
    innerLinkCanonical := c.finish_canonical 0x21 (by decide +kernel)
    outerLinkCanonical := c.finish_canonical 0xaf (by decide +kernel)
    inputRead := fun p h => c.readableScratch p (inside p h)
    keyRead := fun p h => c.readableStack p (keyIn p h)
    macWrite := fun _ h => c.writable_slice 768 32 (by decide) (digest ▸ h)
    stackRead := fun p h => c.readableStack p (workIn p h)
    stackWrite := fun _ h => c.writable_slice 0 696 (by decide) (work ▸ h)
    imageRead := c.shaRead
    shaExecutable := c.shaText }

theorem ExpandCall.finish_fetch {base au s b prk info len ready events} (c : ExpandCall base au s b prk info len)
    (args : FinishArguments base s ready b) (prior : LinkedExecution base au s events (expandFinishState base ready)) :
    FinishFetchAuthority base (expandFinishState base ready) au := by
  refine ⟨prior.keeps_routine finish c.finishLoaded (fun i hi => (c.finishText i hi).2),
    (fun i hi => ⟨c.finish_canonical i hi, (c.finishText i hi).1⟩), (fun i hi => (c.finishText i hi).2), args.df, ?_⟩
  intro i hi
  let called := expandFinishState base ready
  have valid : (finishReturn called).Valid := (args.slot c).symm ▸ c.slice_valid 696 8 (by decide)
  have hit : (finishReturn called).Contains (called.regs.get .rsp + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ valid i hi
  have inside : b.stack.Contains (called.regs.get .rsp + BitVec.ofNat 64 i) :=
    c.stack_inside 696 8 (by decide) (args.slot c ▸ hit)
  exact ⟨c.stack_canonical inside, c.readableStack _ inside⟩

end Crypto.HKDFSHA256.X86_64
