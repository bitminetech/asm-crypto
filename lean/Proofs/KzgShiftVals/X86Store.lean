import Proofs.KzgShiftVals.X86Multiply
import Proofs.KzgShiftVals.X86Copy
import Proofs.KzgShiftVals.X86SeedSupport

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted resultRegion leftRegion rightRegion)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def Site.endOffset : Site → Nat
  | .value => 0x7f
  | .power => 0xa8

def Site.copied : Site → Cpu → Cpu
  | .value => fun s => pairsCopied .rdi 4 (addressed s)
  | .power => pairsCopied .rsp 5

def Site.copyEvents : Site → Cpu → List Event
  | .value => fun s => addressEvents s ++ pairsEvents .rdi 4 (addressed s)
  | .power => pairsEvents .rsp 5

def Site.result (site : Site) (s : Cpu) : Cpu := site.copied (site.childResult s)
def Site.events (site : Site) (s : Cpu) : List Event :=
  site.childEvents s ++ site.copyEvents (site.childResult s)

def CopyFrame (spill link temporary target : Region) (p : Val) : Prop :=
  spill.Contains p ∨ link.Contains p ∨ temporary.Contains p ∨ target.Contains p

structure Effect (site : Site) (base : Val) (spill link temporary : Region) (s t : Cpu) (a b : Fr) : Prop where
  child : ChildEffect site base spill link temporary s (site.childResult s) a b
  inputs : Crypto.Kzg.FrMul.X86_64.Inputs (site.called s) (multiplyBase base)
  leftSeparate : temporary.Disjoint (leftRegion (site.called s))
  rightSeparate : temporary.Disjoint (rightRegion (site.called s))
  outputAddress : resultRegion (site.called s) = temporary
  pc : t.rip = base + BitVec.ofNat 64 site.endOffset
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  keep : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), t.regs.get r = s.regs.get r
  value : (readLimbs t.mem (site.dest s)).value = encodeValue (a * b)
  memory : MemoryFrame s.mem t.mem (CopyFrame spill link temporary ⟨site.dest s, 32⟩)

private theorem result_frame {s t : Cpu} {src : Val} {target : Region}
    (valid : target.Valid) (size : target.bytes = 32)
    (copy : byteView t.mem = writeWords (byteView s.mem) target.base
      (fun i => (byteView s.mem).read64 (src + BitVec.ofNat 64 (8 * i))) 4) :
    MemoryFrame s.mem t.mem target.Contains := by
  intro p outside
  exact copy32_frame valid size copy p outside

private theorem pairs_read {authority : Authority} {src dst : Region}
    (validSrc : src.Valid) (sizeSrc : src.bytes = 32) (validDst : dst.Valid) (sizeDst : dst.bytes = 32)
    (canRead : ∀ p, src.Contains p → canonical p = true ∧ authority.readable p)
    (canWrite : ∀ p, dst.Contains p → canonical p = true ∧ authority.writable p) :
    (∀ k ∈ ([0, 16] : List Val), DataPermitted authority ⟨false, src.base + k, 16⟩) ∧
    (∀ k ∈ ([0, 16] : List Val), DataPermitted authority ⟨true, dst.base + k, 16⟩) := by
  constructor <;> intro k hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
    rcases hk with rfl | rfl
  · exact region_data authority src validSrc false canRead 0 16 (by omega)
  · exact region_data authority src validSrc false canRead 16 16 (by omega)
  · exact region_data authority dst validDst true canWrite 0 16 (by omega)
  · exact region_data authority dst validDst true canWrite 16 16 (by omega)

private theorem pairs_fields (r : GPR) (len : Nat) (s : Cpu) :
    (pairsCopied r len s).regs = s.regs ∧
      (pairsCopied r len s).rip = s.rip + BitVec.ofNat 64 (6 + len + (6 + (len + 1))) ∧
      (pairsCopied r len s).ms = s.ms := by
  refine ⟨rfl, ?_, rfl⟩
  change s.rip + BitVec.ofNat 64 (6 + len) + BitVec.ofNat 64 (6 + (len + 1)) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

structure CopyOutcome (s t : Cpu) (target : Region) (src pc : Val) : Prop where
  rip : t.rip = pc
  stack : t.regs.get .rsp = s.regs.get .rsp
  keep : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), t.regs.get r = s.regs.get r
  live : t.ms = none
  memory : byteView t.mem = writeWords (byteView s.mem) target.base
    (fun i => (byteView s.mem).read64 (src + BitVec.ofNat 64 (8 * i))) 4

private theorem copy_pairs {base : Val} {authority : Authority} {s : Cpu} (r : GPR) (len off : Nat)
    (src dst : Region) (srcShape : src = ⟨s.regs.get .rsp + 32#64, 32⟩)
    (dstShape : dst = ⟨s.regs.get r, 32⟩)
    (srcValid : src.Valid) (dstValid : dst.Valid) (apart : src.Disjoint dst)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (loads : Crypto.X86_64.FieldReplay.decodeAt wrapperDecoder x86Instructions off = some (pairLoad 32) ∧
      Crypto.X86_64.FieldReplay.decodeAt wrapperDecoder x86Instructions (off + 6 + len) = some (pairLoad 48))
    (stores : Crypto.X86_64.FieldReplay.decodeAt wrapperDecoder x86Instructions (off + 6) = some (pairStore r 0 len) ∧
      Crypto.X86_64.FieldReplay.decodeAt wrapperDecoder x86Instructions ((off + 6 + len) + 6) = some (pairStore r 16 (len + 1)))
    (span : off + 6 + len + 6 + (len + 1) ≤ Crypto.Keccak256.byteLength x86Instructions)
    (canRead : ∀ p, src.Contains p → canonical p = true ∧ authority.readable p)
    (canWrite : ∀ p, dst.Contains p → canonical p = true ∧ authority.writable p) :
    LinkedReplay base authority s (pairsEvents r len s) (pairsCopied r len s) ∧
      CopyOutcome s (pairsCopied r len s) dst src.base
        (base + BitVec.ofNat 64 (off + (6 + len + (6 + (len + 1))))) := by
  have sr : src.bytes = 32 := congrArg Region.bytes srcShape
  have dr : dst.bytes = 32 := congrArg Region.bytes dstShape
  obtain ⟨read, write⟩ := pairs_read srcValid sr dstValid dr canRead canWrite
  have re : ∀ k ∈ ([32, 48] : List Val), DataPermitted authority ⟨false, s.regs.get .rsp + k, 16⟩ := by
    intro k member
    rw [srcShape] at read
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simpa only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using read 0 (by simp)
    · simpa only [BitVec.add_assoc, show 32#64 + 16#64 = 48#64 from rfl] using read 16 (by simp)
  have wr : ∀ k ∈ ([0, 16] : List Val), DataPermitted authority ⟨true, s.regs.get r + k, 16⟩ := by
    rw [dstShape] at write
    exact write
  have action := pairs_replay r len image rights pc live loads stores span re wr
  obtain ⟨regs, rip, active⟩ := pairs_fields r len s
  exact ⟨action, ⟨by rw [rip, pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    congrArg (Regs.get · .rsp) regs, fun k _ => congrArg (Regs.get · k) regs, active.trans live, by
      subst src
      subst dst
      exact pairs_memory r len s srcValid dstValid apart⟩⟩

theorem Site.copy_replay (site : Site) {base : Val} {authority : Authority} {s : Cpu}
    (src dst : Region) (source : src = ⟨s.regs.get .rsp + 32#64, 32⟩)
    (target : dst = ⟨site.dest s, 32⟩)
    (srcValid : src.Valid) (dstValid : dst.Valid) (apart : src.Disjoint dst)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 (site.offset + 5)) (live : s.ms = none)
    (canRead : ∀ p, src.Contains p → canonical p = true ∧ authority.readable p)
    (canWrite : ∀ p, dst.Contains p → canonical p = true ∧ authority.writable p) :
    LinkedReplay base authority s (site.copyEvents s) (site.copied s) ∧
      CopyOutcome s (site.copied s) dst src.base (base + BitVec.ofNat 64 site.endOffset) := by
  cases site
  · let t := addressed s
    obtain ⟨regs, rip, active, mem⟩ := address_fields s live
    have keep (k : GPR) (different : .rdi ≠ k) : t.regs.get k = s.regs.get k := by
      change (addressed s).regs.get k = _
      rw [regs, Regs.get_set_ne _ _ _ _ different]
    have stack := keep .rsp (by decide)
    have ptr : t.regs.get .rdi = Site.value.dest s := by
      change (addressed s).regs.get .rdi = _
      rw [regs, Regs.get_set_same]
      rfl
    have srcAt : src = ⟨t.regs.get .rsp + 32#64, 32⟩ := by rw [stack, source]
    have dest : dst = ⟨t.regs.get .rdi, 32⟩ := by rw [ptr, target]
    have addr := address_replay pc live image rights
    have atCopy : t.rip = base + BitVec.ofNat 64 0x6a := by
      change (addressed s).rip = _
      rw [rip, pc, BitVec.add_assoc]
      rfl
    obtain ⟨walk, facts⟩ := copy_pairs .rdi 4 0x6a src dst srcAt dest srcValid dstValid apart
      (addr.keeps_code rights image) rights atCopy active (by decide +kernel) (by decide +kernel)
      (by decide +kernel) canRead canWrite
    refine ⟨addr.append walk, ⟨facts.rip, facts.stack.trans stack, ?_, facts.live, ?_⟩⟩
    · intro k member
      apply (facts.keep k member).trans
      apply keep
      intro eq
      subst k
      exact (by decide : GPR.rdi ∉ [.rbx, .rbp, .r12, .r13, .r14, .r15]) member
    · rw [← mem]
      exact facts.memory
  · exact copy_pairs .rsp 5 0x91 src dst source target srcValid dstValid apart image rights pc live
      (by decide +kernel) (by decide +kernel) (by decide +kernel) canRead canWrite

theorem Site.multiply {base : Val} (site : Site) (c : Invocation base) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.start) (live : s.ms = none)
    (sp : s.regs.get .rsp = (powerArea c.cpu).base)
    (wrapper : loaded x86Instructions base s)
    (image : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) s)
    (memory : MemoryFrame c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (outValid : (⟨site.dest s, 32⟩ : Region).Valid) (rightValid : (⟨site.right s, 32⟩ : Region).Valid)
    (stackApart : (innerStack c.cpu).Disjoint ⟨site.dest s, 32⟩)
    (rightApart : (innerStack c.cpu).Disjoint ⟨site.right s, 32⟩)
    (temporaryApartL : (temporaryArea c.cpu).Disjoint ⟨site.dest s, 32⟩)
    (temporaryApartR : (temporaryArea c.cpu).Disjoint ⟨site.right s, 32⟩)
    (allowedL : ∀ p, (⟨site.dest s, 32⟩ : Region).Contains p → (scope base c.cpu c.n).exclusive p)
    (allowedR : ∀ p, (⟨site.right s, 32⟩ : Region).Contains p → (scope base c.cpu c.n).protected p)
    (a b : Fr) (aValue : (readLimbs s.mem (site.dest s)).value = encodeValue a)
    (bValue : (readLimbs s.mem (site.right s)).value = encodeValue b) :
    LinkedReplay base c.authority s (site.events s) (site.result s) ∧
      Effect site base (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) s (site.result s) a b := by
  obtain ⟨run, child⟩ := site.multiply_child c s pc live sp wrapper image memory outValid rightValid
    stackApart rightApart temporaryApartL temporaryApartR allowedL allowedR a b aValue bValue
  let t := site.childResult s
  have source : temporaryArea c.cpu = ⟨t.regs.get .rsp + 32#64, 32⟩ := by
    have eq : (temporaryArea c.cpu).base = t.regs.get .rsp + 32#64 := by rw [temporary_base, child.stack, sp]
    change (⟨(temporaryArea c.cpu).base, 32⟩ : Region) = _
    rw [eq]
  have target : site.dest t = site.dest s := by
    cases site
    · unfold Site.dest
      rw [child.keep .r13 (by decide), child.keep .rbx (by decide)]
    · exact child.stack
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have valid := area_valid c (by decide : 80 + 32 ≤ 168)
  obtain ⟨copy, actual⟩ := site.copy_replay (temporaryArea c.cpu) ⟨site.dest s, 32⟩
    source (by rw [target]) valid outValid temporaryApartL (run.keeps_code rights wrapper) rights child.pc child.live
    (fun p h => c.readable p (Or.inr (Or.inl (temporary_inside c p h))))
    (fun p h => c.writable p (allowedL p h))
  have value := copy32_value actual.memory
  have frame := result_frame outValid rfl actual.memory
  refine ⟨run.append copy, ⟨child, child.inputs, child.outputLeft, child.outputRight, child.outputArea,
    actual.rip, actual.stack.trans child.stack, actual.live, ?_, ?_, ?_⟩⟩
  · exact fun r h => (actual.keep r h).trans (child.keep r h)
  · exact (congrArg _ value).trans child.value
  · intro p outside
    exact (frame p (fun h => outside (Or.inr (Or.inr (Or.inr h))))).trans
      (child.memory p (fun h => outside (h.imp_right (fun h => h.imp_right Or.inl))))

end Crypto.Kzg.ShiftVals.X86_64
