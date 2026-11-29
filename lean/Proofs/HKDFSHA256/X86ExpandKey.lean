import Proofs.HKDFSHA256.X86ExpandResources
import Proofs.HKDFSHA256.X86ExpandCalls

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.X86_64 (routineAddress key keyImage shaAddress LinkedExecution enteredFrame
  KeyResources KeyFetchAuthority keyInput keyOutput keyWorkspace keyReturn keyNativeEvents key_execution_from_caller
  rangeEvents store64_outside frame_saved_outside)

set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

structure KeyArguments (base : Val) (s ready : Cpu) (b : ExpandBuffers) : Prop where
  input : (expandKeyState base ready).regs.get .rdi = b.prk.base
  output : (expandKeyState base ready).regs.get .rsi = localStack s
  sp : (expandKeyState base ready).regs.get .rsp = localStack s - 8#64
  memory : (expandKeyState base ready).mem = ready.mem.writeSize .q (localStack s - 8#64)
    (routineAddress base expand + 0x6e#64)
  live : (expandKeyState base ready).ms = none
  df : (expandKeyState base ready).flags.df = false

theorem make_key_arguments {base b s ready length} (params : Parameters b ready length)
    (sp : ready.regs.get .rsp = localStack s) (live : ready.ms = none) (df : ready.flags.df = false) :
    KeyArguments base s ready b := by
  constructor <;> simp (config := {decide := true}) only [expandKeyState, Cpu.setRip, Cpu.push,
    Cpu.setReg, Cpu.writeMem, Size.bytes, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same,
    params.prk, sp, live, df] <;> rfl

theorem KeyArguments.link {base s ready b} (args : KeyArguments base s ready b) :
    (expandKeyState base ready).mem.readSize .q ((expandKeyState base ready).regs.get .rsp) =
      routineAddress base expand + 0x6e#64 := by
  rw [args.memory, args.sp]
  exact read64_write64 _ _ _

theorem KeyArguments.work {base s ready b} (args : KeyArguments base s ready b) {au prk info len}
    (c : ExpandCall base au s b prk info len) :
    keyWorkspace (expandKeyState base ready) = regionSlice b.stack 128 568 := by
  rw [c.stack_slice 128 568 (by decide)]
  unfold keyWorkspace
  rw [args.sp, localStack, BitVec.sub_sub, BitVec.sub_sub]
  rfl

theorem KeyArguments.block {base s ready b} (args : KeyArguments base s ready b) {au prk info len}
    (c : ExpandCall base au s b prk info len) :
    keyOutput (expandKeyState base ready) = regionSlice b.stack 704 64 := by
  rw [c.stack_slice 704 64 (by decide)]
  simp only [keyOutput, args.output, localStack]

theorem KeyArguments.slot {base s ready b} (args : KeyArguments base s ready b) {au prk info len}
    (c : ExpandCall base au s b prk info len) :
    keyReturn (expandKeyState base ready) = regionSlice b.stack 696 8 := by
  rw [c.call_slot]
  simp only [keyReturn, args.sp]

theorem ExpandCall.key_resources {base au s b prk info len ready} (c : ExpandCall base au s b prk info len)
    (args : KeyArguments base s ready b) : KeyResources base (expandKeyState base ready) b.prk.bytes au := by
  let called := expandKeyState base ready
  have work := args.work c
  have block := args.block c
  have slot := args.slot c
  have input : keyInput called b.prk.bytes = b.prk := by
    change (⟨(expandKeyState base ready).regs.get .rdi, b.prk.bytes⟩ : Region) = b.prk
    rw [args.input]
  have workInside (p : Val) (h : (keyWorkspace called).Contains p) : b.stack.Contains p :=
    c.stack_inside 128 568 (by decide) (work ▸ h)
  have blockInside (p : Val) (h : (keyOutput called).Contains p) : b.stack.Contains p :=
    c.stack_inside 704 64 (by decide) (block ▸ h)
  have stackSha := c.code_stack_disjoint (r := imageRegion (shaAddress base))
    (fun _ h => .inr (.inr (.inr h)))
  have stackKey := c.code_stack_disjoint (r := keyImage base) (fun _ h => .inr (.inl h))
  have spSize := c.local_below
  have spAlign := c.local_aligned
  have returnSize := frame_base_end (localStack s) 8 (by omega)
  change (localStack s - 8#64).toNat + 8 = (localStack s).toNat at returnSize
  refine {
    available := by rw [args.sp]; omega
    aligned := by rw [args.sp]; omega
    inputAligned := by rw [args.input]; exact c.prkAligned
    inputValid := input.symm ▸ c.valid.prk
    outputValid := block.symm ▸ c.slice_valid 704 64 (by decide)
    returnValid := slot.symm ▸ c.slice_valid 696 8 (by decide)
    imageValid := c.shaValid
    keyImageValid := c.keyValid
    stackInput := by rw [input]; exact fun p h => c.valid.stackInput.1 p ⟨workInside p h.1, h.2⟩
    stackOutput := by
      rw [work, block]
      exact regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (c.stack_bytes.symm ▸ (by decide : 704 + 64 ≤ 864))
    stackImage := fun p h => stackSha p ⟨workInside p h.1, h.2⟩
    stackKeyImage := fun p h => stackKey p ⟨workInside p h.1, h.2⟩
    outputInput := by rw [input]; exact fun p h => c.valid.stackInput.1 p ⟨blockInside p h.1, h.2⟩
    outputImage := fun p h => stackSha p ⟨blockInside p h.1, h.2⟩
    outputKeyImage := fun p h => stackKey p ⟨blockInside p h.1, h.2⟩
    returnOutput := by
      rw [slot, block]
      exact regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (c.stack_bytes.symm ▸ (by decide : 704 + 64 ≤ 864))
    inputCanonical := by
      rw [input]
      exact fun p h => c.canonicalBuffers p (.inl (.inr (.inl h)))
    outputCanonical := fun p h => c.stack_canonical (blockInside p h)
    stackCanonical := fun p h => c.stack_canonical (workInside p h)
    codeCanonical := fun _ h => c.sha_canonical h
    helperCanonical := fun _ h => c.key_canonical h
    returnCanonical := by rw [args.link]; exact (c.text 0x6e (by decide +kernel)).1
    inputRead := by rw [input]; exact c.readablePrk
    outputWrite := fun _ h => c.writable_slice 704 64 (by decide) (block ▸ h)
    stackRead := fun p h => c.readableStack p (workInside p h)
    stackWrite := fun _ h => c.writable_slice 128 568 (by decide) (work ▸ h)
    codeRead := c.shaRead
    shaExecutable := c.shaText }

theorem ExpandCall.key_fetch {base au s b prk info len ready} (c : ExpandCall base au s b prk info len)
    (args : KeyArguments base s ready b) : KeyFetchAuthority base (expandKeyState base ready) au := by
  refine ⟨?_, fun i hi => (c.keyText i hi).2, ?_⟩
  · intro i hi
    have on := caller_region_contains_offset (keyImage base) c.keyValid i hi
    exact ⟨c.key_canonical on, (c.keyText i hi).1⟩
  · intro i hi
    have valid : (keyReturn (expandKeyState base ready)).Valid := (args.slot c).symm ▸ c.slice_valid 696 8 (by decide)
    have on := caller_region_contains_offset _ valid i (show i < 8 from hi)
    have contained : (keyReturn (expandKeyState base ready)).Contains
        ((expandKeyState base ready).regs.get .rsp + BitVec.ofNat 64 i) := on
    have inside : b.stack.Contains ((expandKeyState base ready).regs.get .rsp + BitVec.ofNat 64 i) :=
      c.stack_inside 696 8 (by decide) (args.slot c ▸ contained)
    exact ⟨c.stack_canonical inside, c.readableStack _ inside⟩

structure KeyResult (base : Val) (b : ExpandBuffers) (s out : Cpu) (prk info : ByteList) (length : Nat) : Prop where
  pc : out.rip = routineAddress base expand + 0x6e#64
  sp : out.regs.get .rsp = localStack s
  live : out.ms = none
  df : out.flags.df = false
  infoPtr : out.regs.get .rbp = b.info.base
  scratch : out.regs.get .r12 = b.scratch.base
  output : out.regs.get .r13 = b.output.base
  lengthValue : out.regs.get .r14 = BitVec.ofNat 64 length
  infoCount : out.regs.get .rbx = BitVec.ofNat 64 info.bytes.size
  bytes : ∀ i : Fin 64, out.mem.read (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  spills : ∀ p, (savedFrame s).Contains p → out.mem.read p = (enteredFrame .hkdfExpand s).mem.read p
  frame : ∀ p, ¬ b.stack.Contains p → out.mem.read p = s.mem.read p

theorem ExpandCall.normalize_key {base au s b prk info len ready events}
    (c : ExpandCall base au s b prk info len) (prior : LinkedExecution base au s events ready)
    (preflight : Preflight base b s ready prk info len) (ok : expandStatus b prk info len = 0) :
    ∃ out obs, LinkedExecution base au ready obs out ∧
      obs = rangeEvents keyCallCode ready ++ keyNativeEvents base (expandKeyState base ready) prk ∧
      KeyResult base b s out prk info len := by
  have atCall := preflight.next
  rw [ok] at atCall
  obtain ⟨pc, params, count⟩ := atCall
  let called := expandKeyState base ready
  have args := make_key_arguments (base := base) params preflight.sp preflight.live preflight.direction
  have run := expand_key_fetched ready pc preflight.live preflight.direction
    (prior.keeps_routine expand c.loaded (fun i hi => (c.text i hi).2.2)) c.text c.key_target
    (preflight.sp.symm ▸ c.call_push)
  have all := prior.append run
  have pushOutside (p : Val) (off : ¬ (regionSlice b.stack 696 8).Contains p) :
      called.mem.read p = ready.mem.read p := by
    rw [args.memory]
    apply store64_outside
    have away := caller_outside_delta _ (c.slice_valid 696 8 (by decide)) p off
    rw [c.call_slot] at away
    exact away
  have proOutside (p : Val) (off : ¬ (savedFrame s).Contains p) :
      ready.mem.read p = s.mem.read p := by
    rw [preflight.memory]
    exact frame_saved_outside .hkdfExpand s p (caller_outside_delta _ c.saved_valid p off)
  have keyEncoding : EncodedByteList (byteView called.mem) (called.regs.get .rdi) prk := by
    rw [args.input]
    apply c.data.prkBytes.preserved c.data.prkLayout c.data.prkFits c.valid.prk
    intro p on
    exact congrArg (fun v => some (none, v))
      ((pushOutside p (fun h => c.valid.stackInput.1 p ⟨c.stack_inside 696 8 (by decide) h, on⟩)).trans
       (proOutside p (fun h => c.valid.stackInput.1 p ⟨c.saved_inside p h, on⟩)))
  obtain ⟨out, ⟨inv⟩⟩ := key_execution_from_caller base called prk b.prk.bytes au c.data.prkLayout
    c.data.prkFits c.data.prkSize c.data.prkLength keyEncoding (c.key_resources args) rfl args.live args.df
    c.sha_target (c.sha_loaded_after all) (all.keeps_routine key c.keyLoaded (fun i hi => (c.keyText i hi).2))
  have regs (r : GPR) (notSP : r ≠ .rsp) (notDst : r ≠ .rsi) :
      called.regs.get r = ready.regs.get r := by
    simp only [called, expandKeyState, Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Value.writeView_q,
      Regs.get_set_ne _ _ _ _ (Ne.symm notSP), Regs.get_set_ne _ _ _ _ (Ne.symm notDst)]
  have sp : out.regs.get .rsp = localStack s := by rw [inv.sp, args.sp, BitVec.sub_add_cancel]
  refine ⟨out, _, run.append (inv.native (c.key_fetch args)), rfl,
    ⟨inv.link.trans args.link, sp, inv.live, inv.direction.trans args.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (inv.saved ⟨1, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.info)
  · exact (inv.saved ⟨2, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.scratch)
  · exact (inv.saved ⟨3, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.output)
  · exact (inv.saved ⟨4, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.length)
  · exact (inv.saved ⟨0, by decide⟩).trans ((regs _ (by decide) (by decide)).trans count)
  · intro i
    rw [← args.output]
    exact inv.bytes i
  · intro p on
    have saved := c.saved_slice ▸ on
    have away (off n : Nat) (fit : off + n ≤ 808) : ¬ (regionSlice b.stack off n).Contains p := by
      intro hit
      exact regionSlices_disjoint _ off n 808 48 c.valid.stack fit
        (c.stack_bytes.symm ▸ (by decide : 808 + 48 ≤ 864)) p ⟨hit, saved⟩
    exact (inv.frame p (fun hit => away 128 568 (by decide) (args.work c ▸ hit))
      (fun hit => away 704 64 (by decide) (args.block c ▸ hit))).trans
      ((pushOutside p (away 696 8 (by decide))).trans (congrArg (fun m : Mem => m.read p) preflight.memory))
  · intro p off
    exact (inv.frame p (fun hit => off (c.stack_inside 128 568 (by decide) (args.work c ▸ hit)))
      (fun hit => off (c.stack_inside 704 64 (by decide) (args.block c ▸ hit)))).trans
      ((pushOutside p (fun hit => off (c.stack_inside 696 8 (by decide) hit))).trans
       (proOutside p (fun hit => off (c.saved_inside p hit))))

end Crypto.HKDFSHA256.X86_64
