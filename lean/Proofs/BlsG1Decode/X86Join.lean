import Proofs.BlsG1Decode.X86SubgroupResult
import Proofs.Ed25519FePow.X86FreshValues

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event savedReg DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1InSubgroup.X86_64 (boolWord read_point_frame initialPoint NativeResult inputRegion
  read_word_of_frame ownedStack outputRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)
open Crypto.BlsG1Double (readPoint decode pointRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (CallerResult callerPoint callerOutput callerFrame callerEncoded)
open Crypto.Ed25519.FePow.X86_64 (read_outside_write)

theorem parse_status {adx base rights u out es} {point : BlsG1Neg.Point}
    (done : ParseReturn adx base rights u out es) :
    (BlsG1Uncompress.reference (callerEncoded u) = none →
      out.regs.get .rax = 10#64 ∧ ∀ p, (callerOutput u).Contains p → out.mem.read p = u.mem.read p) ∧
    (BlsG1Uncompress.reference (callerEncoded u) = some point →
      out.regs.get .rax = 0#64 ∧ callerPoint u out = point) := by
  constructor <;> intro ref <;> have val := done.result.value <;> rw [ref] at val <;> exact val

theorem parsed_return_pc {adx base rights s u t es} (entry : ParserEntered base s u)
    (done : ParseReturn adx base rights u t es) :
    t.rip = base + 32#64 := by
  rw [done.result.abi.returnPC, entry.memory, entry.stack, Crypto.X86_64.read64_write64]
  rfl

theorem parsed_return_sp {adx base rights s u t es} (entry : ParserEntered base s u)
    (done : ParseReturn adx base rights u t es) :
    t.regs.get .rsp = s.regs.get .rsp - 216#64 := by
  rw [done.result.abi.stack, entry.stack]
  bv_omega

theorem parsed_return_dst {adx base rights s u t es} (entry : ParserEntered base s u)
    (done : ParseReturn adx base rights u t es) :
    t.regs.get .rbp = s.regs.get .rsi :=
  (done.result.abi.saved (1 : Fin 6)).trans entry.savedOutput

theorem point_slice (s : Cpu) : pointSlot s = slice (fullStack s) 2288 144 := by
  unfold pointSlot fullStack slice
  congr 1
  bv_omega

theorem flag_slice (s : Cpu) : flagSlot s = slice (fullStack s) 2432 8 := by
  unfold flagSlot fullStack slice
  congr 1
  bv_omega

theorem read_flag_grant {adx base rights s} {t : Cpu} (res : WrapperResources adx base rights s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 216#64) :
    ∀ p, DataByte ⟨false, t.regs.get .rsp + 144#64, 8⟩ p → X86.canonical p = true ∧ rights.readable p := by
  rintro p ⟨j, fits, rfl⟩
  change j < 8 at fits
  have valid : (flagSlot s).Valid := by
    rw [flag_slice]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  have held := caller_region_contains_offset (flagSlot s) valid j fits
  change (flagSlot s).Contains (s.regs.get .rsp - 216#64 + 144#64 + BitVec.ofNat 64 j) at held
  rw [sp]
  exact res.read _ (slice_inside _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide) _ (flag_slice s ▸ held))

theorem parser_point_after_call {adx base rights s z prior u} (res : WrapperResources adx base rights s)
    (parser : ParserEntered base s z) (entry : SubgroupEntered base s prior u) :
    readPoint (byteView u.mem) (u.regs.get .rdi) = callerPoint z prior := by
  rw [entry.point, show (pointSlot s).base = z.regs.get .rsi from parser.scratch.symm]
  change readPoint (byteView u.mem) (z.regs.get .rsi) =
    readPoint (byteView prior.mem) (z.regs.get .rsi)
  rw [parser.scratch]
  have valid : (pointSlot s).Valid := by
    rw [point_slice]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  apply read_point_frame valid
  intro p hit
  change (pointSlot s).Contains p at hit
  have noHit : 8 ≤ (p - (s.regs.get .rsp - 224#64)).toNat := by
    by_contra below
    have b := Nat.lt_of_not_ge below
    let j := (p - (s.regs.get .rsp - 224#64)).toNat
    have pos : p = s.regs.get .rsp - 224#64 + BitVec.ofNat 64 j := by
      dsimp only [j]
      rw [BitVec.ofNat_toNat]
      bv_omega
    have addr : s.regs.get .rsp - 224#64 + BitVec.ofNat 64 j =
        (slice (fullStack s) 2280 8).base + BitVec.ofNat 64 j := by
      unfold slice fullStack
      dsimp only
      bv_omega
    have linkValid := slice_valid _ 2280 8 res.extent (by change _ ≤ 2512; decide) (by decide)
    have linkHit := caller_region_contains_offset (slice (fullStack s) 2280 8) linkValid j b
    rw [← addr, ← pos] at linkHit
    exact slices_disjoint _ 2280 8 2288 144 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨linkHit, point_slice s ▸ hit⟩
  exact byteView_cells (by rw [entry.memory]; exact read_outside_write _ _ _ _ noHit)

theorem subgroup_wrapper_values {adx base rights s prior u es}
    (res : WrapperResources adx base rights s) (static : SubgroupStatic adx base rights s)
    (aligned : (s.regs.get .rsp).toNat % 16 = 8)
    (path : LinkedReplay (family adx base) rights s es u) (entry : SubgroupEntered base s prior u)
    {point : BlsG1Neg.Point} {input : BlsFpNeg.FieldElement}
    (parser : BlsG1Uncompress.reference input = some point)
    (stored : readPoint (byteView u.mem) (u.regs.get .rdi) = point)
    (literals : SubgroupLiterals adx (subgroupBase base) s) {v events}
    (result : SubgroupReturn (subgroup_caller res static aligned path entry parser stored literals) v events) :
    v.rip = base + 58#64 ∧
    v.regs.get .rsp = s.regs.get .rsp - 216#64 ∧
    v.regs.get .rbp = prior.regs.get .rbp ∧
    flag v = boolWord (decode point).inSubgroup ∧
    v.ms = none ∧ readPoint (byteView v.mem) (pointSlot s).base = point := by
  have stack : v.regs.get .rsp = s.regs.get .rsp - 216#64 := by
    have abi : v.regs.get .rsp = u.regs.get .rsp + 8#64 := result.value.stack
    rw [abi, entry.stack]; bv_omega
  have pc : v.rip = u.mem.readSize .q (u.regs.get .rsp) := result.value.link
  have saved : v.regs.get .rbp = u.regs.get .rbp := result.value.saved (1 : Fin 6)
  have lived := result.value.live
  have flagValue : v.mem.readSize .q (u.regs.get .rsi) =
      boolWord (decode (readPoint (byteView u.mem) (u.regs.get .rdi))).inSubgroup := result.value.reply
  rw [stored, entry.flag] at flagValue
  refine ⟨pc.trans (subgroup_link entry), stack, saved.trans entry.savedOutput, ?_, lived, ?_⟩
  · unfold flag flagSlot at *
    rw [stack]
    exact flagValue
  · have region : inputRegion u = pointSlot s := by unfold inputRegion pointRegion pointSlot; rw [entry.point]; rfl
    rw [← region, show (inputRegion u).base = u.regs.get .rdi from rfl, ← stored]
    have input := (subgroup_slots entry).1
    have output := (subgroup_slots entry).2.1
    have own := (subgroup_slots entry).2.2
    have valid : (inputRegion u).Valid := by
      rw [input]
      exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
    apply read_point_frame valid
    intro p hit
    change (inputRegion u).Contains p at hit
    have h := input ▸ hit
    apply byteView_cells
    apply result.frame
    · intro held
      exact slices_disjoint _ 0 2280 2288 144 res.extent (by decide)
        (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨own ▸ held, h⟩
    · intro held
      exact slices_disjoint _ 2288 144 2432 8 res.extent (by decide)
        (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨h, output ▸ held⟩

end Crypto.BlsG1Decode.X86_64
