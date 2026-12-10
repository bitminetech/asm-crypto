import Proofs.BlsG1Uncompress.X86CallerImage
import Proofs.BlsG1Uncompress.X86CaptureFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

def wrapperImage (fast : Bool) : CompleteImage fast :=
  .inl (.inr (.inr (match fast with | false => .inl () | true => .inl ())))

theorem caller_wrapper_code {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) :
    loaded (profileWrapperBytes fast) base s ∧
    CodeAuthority (profileWrapperBytes fast) base (callerAuthority fast base s rights) := by
  cases fast
  · exact ⟨resources.image.code (wrapperImage false), caller_code_authority resources (wrapperImage false)⟩
  · exact ⟨resources.image.code (wrapperImage true), caller_code_authority resources (wrapperImage true)⟩

theorem caller_frame_valid {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) : (callerFrame s).Valid := by
  change (s.regs.get .rsp - 1368#64).toNat + 1368 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using resources.stackAvailable)]
  have lower := resources.stackAvailable
  have upper := (s.regs.get .rsp).isLt
  simp only [BitVec.toNat_ofNat]; omega

theorem capture_caller_grants {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) :
    DataGrants (callerAuthority fast base s rights) capture s := by
  apply capture_grants _ s resources.live
  intro i fits p hit
  obtain ⟨j, bound, rfl⟩ := hit
  change j < 8 at bound
  have address : s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      (callerFrame s).base + BitVec.ofNat 64 (1368 - 8 * (i + 1) + j) := by
    change _ = s.regs.get .rsp - 1368#64 + _
    have subs : 1368 - 8 * (i + 1) + 8 * (i + 1) = 1368 := by omega
    have offset := congrArg (BitVec.ofNat 64) subs
    rw [BitVec.ofNat_add] at offset ⊢
    bv_omega
  dsimp only
  rw [address]
  have owned := caller_region_contains_offset (callerFrame s) (caller_frame_valid resources)
    (1368 - 8 * (i + 1) + j) (by change _ < 1368; omega)
  exact ⟨resources.canonicalBorrow _ (Or.inr (Or.inl owned)),
    resources.writeBorrow _ (Or.inl owned), Or.inl owned⟩

def callerHeaderState (s : Cpu) : Cpu := step readHeader (execute capture s)

theorem caller_read_input {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s) (j : Nat) (bound : j < 48) :
    let p := s.regs.get .rdi + BitVec.ofNat 64 j
    canonical p = true ∧ (callerAuthority fast base s rights).readable p ∧
      ¬(callerAuthority fast base s rights).writable p := by
  let p := s.regs.get .rdi + BitVec.ofNat 64 j
  have hit := caller_region_contains_offset (callerInput s) resources.inputValid j bound
  have shared : (callerScope fast base s).shared p := Or.inl hit
  exact ⟨resources.canonicalBorrow p (Or.inl shared), ⟨resources.readBorrow p (Or.inl shared), Or.inl shared⟩,
    fun h => resources.separate p h.2 shared⟩

theorem paired_caller_header {fast : Bool} {base : Val} {a b : Cpu} {rightsA rightsB : Authority}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stack : a.regs.get .rsp = b.regs.get .rsp)
    (input : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi)) :
    ∃ events, LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events
        (callerHeaderState a) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events
        (callerHeaderState b) ∧
      (callerHeaderState a).regs.get .r12 = (callerHeaderState b).regs.get .r12 ∧
      (callerHeaderState a).rip = base + 0x1b#64 ∧ (callerHeaderState b).rip = base + 0x1b#64 ∧
      (callerHeaderState a).ms = none ∧ (callerHeaderState b).ms = none ∧ events.length = 10 := by
  let x := execute capture a
  let y := execute capture b
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨front, pushA, pushB, ca, cb, midA, midB, countFront⟩ := profile_paired_capture_linked fast a b
    (by simpa using left.entry) (by simpa using right.entry) imageA imageB codeA codeB
    left.live right.live stack (capture_caller_grants left) (capture_caller_grants right)
  have nextA : x.rip = base + 0x17#64 := by rw [ca.pc, left.entry]
  have nextB : y.rip = base + 0x17#64 := by rw [cb.pc, right.entry]
  have byteA : x.mem.readSize .b (x.regs.get .rbx) = a.mem.readSize .b (a.regs.get .rdi) := by
    rw [ca.input]
    change x.mem.readN _ 1 = a.mem.readN _ 1
    apply Mem.readN_congr
    intro j h
    exact pushA.keeps_unwritable _ (caller_read_input left j (by omega)).2.2
  have byteB : y.mem.readSize .b (y.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rdi) := by
    rw [cb.input]
    change y.mem.readN _ 1 = b.mem.readN _ 1
    apply Mem.readN_congr
    intro j h
    exact pushB.keeps_unwritable _ (caller_read_input right j (by omega)).2.2
  have loadA : canonical (x.regs.get .rbx) = true ∧
      (callerAuthority fast base a rightsA).readable (x.regs.get .rbx) := by
    rw [ca.input]; simpa using And.intro (caller_read_input left 0 (by decide)).1
      (caller_read_input left 0 (by decide)).2.1
  have loadB : canonical (y.regs.get .rbx) = true ∧
      (callerAuthority fast base b rightsB).readable (y.regs.get .rbx) := by
    rw [cb.input]; simpa using And.intro (caller_read_input right 0 (by decide)).1
      (caller_read_input right 0 (by decide)).2.1
  obtain ⟨back, readA, readB, ha, hb, sameHeader, countBack⟩ := profile_paired_header_load fast x y nextA nextB
    midA midB codeA codeB ca.live cb.live (ca.input.trans (input.trans cb.input.symm))
    (byteA.trans (header.trans byteB.symm)) loadA loadB
  refine ⟨front ++ back, wrapper_in_complete (pushA.append readA), wrapper_in_complete (pushB.append readB),
    sameHeader, ?_, ?_, ha.live, hb.live, by simp only [List.length_append, countFront, countBack]⟩
  · rw [show (callerHeaderState a).rip = _ from ha.pc, nextA, BitVec.add_assoc]; rfl
  · rw [show (callerHeaderState b).rip = _ from hb.pc, nextB, BitVec.add_assoc]; rfl

end Crypto.BlsG1Uncompress.X86_64
