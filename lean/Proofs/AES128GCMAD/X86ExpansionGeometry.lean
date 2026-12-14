import Proofs.AES128GCMAD.X86GuardResult
import Proofs.AES128CTR.X86ExpandGeometry

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack workspace_address callStack keyBuffer)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.AES128CTR.X86_64 (ExpandLayout ExpandRegions expand_scratch_inside CtrCodeLoaded CtrCodeAuthority expandStack
  expandStackRegion expandScheduleRegion expandKeyRegion literalRegion)

structure WorkRegisters {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  arguments : WrapperArguments call.cpu s
  count : (s.regs.get .r15).toNat = call.sealed.bytes.size - 16

theorem WorkRegisters.saved {base : Val} {call : Invocation base} {s out : Cpu} (args : WorkRegisters call s)
    (kept : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) : WorkRegisters call out :=
  ⟨⟨(kept 0).trans args.arguments.key, (kept 1).trans args.arguments.nonce, (kept 2).trans args.arguments.sealed,
    (kept 3).trans args.arguments.associated, (kept 4).trans args.arguments.output⟩,
    (congrArg BitVec.toNat (kept 5)).trans args.count⟩

theorem cipher_images {base : Val} {s : Cpu} (loaded : ImagesLoaded base s) : CtrCodeLoaded (aesBase base) s :=
  fun routine => loaded (.cipher routine)

theorem cipher_rights {base : Val} {authority : Authority} (rights : ImagesAllowed base authority) : CtrCodeAuthority (aesBase base) authority :=
  fun routine => ⟨(rights (.cipher routine)).code, (rights (.cipher routine)).separate⟩

structure PlacedExpansion {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = Crypto.AES128CTR.X86_64.expandPC (aesBase base) 0
  rsp : s.regs.get .rsp = wrapperStack call.cpu - 8#64
  key : s.regs.get .rdi = call.cpu.regs.get .rdi
  schedule : s.regs.get .rsi = wrapperStack call.cpu
  resume : s.mem.readSize .q (s.regs.get .rsp) = wrapperPC base 0x5a
  work : WorkRegisters call s

set_option maxRecDepth 10000 in
theorem expansion_geometry {base : Val} (call : Invocation base) {s : Cpu} (placed : PlacedExpansion call s) :
    ExpandRegions call.authority s ∧ ExpandLayout (aesBase base) s := by
  have stack : expandStackRegion s = regionSlice (callStack call.cpu) 0 664 := by
    rw [expandStackRegion, expandStack, callerStack, placed.rsp, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have schedule : expandScheduleRegion s = regionSlice (callStack call.cpu) 664 704 := by
    rw [expandScheduleRegion, placed.schedule, workspace_address]
    rfl
  have key : expandKeyRegion s = keyBuffer call.cpu := by rw [expandKeyRegion, placed.key]; rfl
  have work := stack_slot call 0 664 (by decide)
  have dest := stack_slot call 664 704 (by decide)
  have st (p : Val) (hit : (expandStackRegion s).Contains p) : (callStack call.cpu).Contains p := work.2 p (stack ▸ hit)
  have dst (p : Val) (hit : (expandScheduleRegion s).Contains p) : (callStack call.cpu).Contains p := dest.2 p (schedule ▸ hit)
  have rights : ExpandRegions call.authority s := ⟨stack ▸ work.1, key ▸ call.keyAccess.valid, schedule ▸ dest.1,
    fun p hit => call.stackAccess.read p (st p hit), fun p hit => call.stackAccess.write p (st p (expand_scratch_inside s p hit)),
    fun p hit => call.keyAccess.read p (key ▸ hit), fun p hit => call.stackAccess.read p (dst p hit),
    fun p hit => call.stackAccess.write p (dst p hit)⟩
  refine ⟨rights, ⟨rights.stackValid, rights.keyValid, rights.outputValid, call.literalsAllowed.valid, ?_, ?_, ?_, ?_⟩⟩
  · intro p hit
    exact call.separate p (.inl (st p hit.1)) (.inl (key ▸ hit.2))
  · rw [stack, schedule]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 664 + 704 ≤ 1536; decide)
  · intro p hit
    exact call.separate p (.inl (st p hit.1)) (.inr (.inr (.inr (.inr (.inr (.inl hit.2))))))
  · intro p hit
    exact call.separate p (.inl (dst p hit.1)) (.inr (.inr (.inr (.inr (.inr (.inl hit.2))))))

end Crypto.AES128GCMAD.X86_64
