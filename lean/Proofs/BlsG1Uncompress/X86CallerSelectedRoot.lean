import Proofs.BlsG1Uncompress.X86CallerSignResult
import Proofs.BlsG1Uncompress.X86SignReplay

set_option maxRecDepth 24000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (toLE)

abbrev callerWantsRoot (s : Cpu) (n : Nat) : Prop :=
  ((callerHeaderState s).regs.get .r12 >>> (5 : Nat)) &&& 1#64 =
    Crypto.BlsFpSignBit.reference (toLE 48 n)

def signDestination (keep : Bool) : Nat := if keep then 0x295 else 0x222

structure CallerSelectedRoot (base : Val) (keep : Bool) (s out : Cpu) (n : Nat) : Prop where
  pc : out.rip = base + BitVec.ofNat 64 (signDestination keep)
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  checkpoint : BeforeOutput s out
  x : (readLimbs out.mem (out.regs.get .rsp)).value = callerX s
  y : (readLimbs out.mem (out.regs.get .rsp + 48#64)).value = n

theorem caller_select_root_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {n : Nat} {events}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp)
    (headerEq : (callerHeaderState a).regs.get .r12 = (callerHeaderState b).regs.get .r12)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events t)
    (fa : CallerSignFacts base a s n) (fb : CallerSignFacts base b t n) :
    ∃ es, let keep := decide (callerWantsRoot a n)
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a es (execute selectSignCode s) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b es (execute selectSignCode t) ∧
      CallerSelectedRoot base keep a (execute selectSignCode s) n ∧
      CallerSelectedRoot base keep b (execute selectSignCode t) n ∧ es.length ≤ events.length + 100 := by
  have target : canonical (base + 0x295#64) = true :=
    caller_wrapper_target left 0x295 (by cases fast <;> decide +kernel)
  have signRead {o x : Cpu} {rights : Authority} (res : CallerResources fast base rights o)
      (f : CallerSignFacts base o x n) (p : Val)
      (atWord : DataByte ⟨false, x.regs.get .rsp + 192#64, 8⟩ p) :
      canonical p = true ∧ (callerAuthority fast base o rights).readable p := by
    obtain ⟨j, fits, rfl⟩ := atWord
    have ptr : x.regs.get .rsp + 192#64 = (regionSlice (callerFrame o) 1296 8).base := by
      rw [f.stack]
      change o.regs.get .rsp - 264#64 + 192#64 = o.regs.get .rsp - 1368#64 + 1296#64
      bv_omega
    rw [ptr]
    apply caller_frame_slice_read res 1296 8 (by decide)
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ (caller_frame_valid res)
      (by change _ ≤ 1368; decide)) j fits
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨_, ra, rb, count⟩ := select_sign_paired fast s t fa.pc fb.pc fa.live fb.live
    (by rw [fa.stack, fb.stack, stackEq])
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
    (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB target (signRead left fa) (signRead right fb)
  have result {o x : Cpu} (f : CallerSignFacts base o x n)
      (head : (callerHeaderState o).regs.get .r12 = (callerHeaderState a).regs.get .r12) :
      CallerSelectedRoot base (decide (callerWantsRoot a n)) o (execute selectSignCode x) n := by
    have dest : canonical (x.rip + 134#64) = true := by rw [f.pc, BitVec.add_assoc]; exact target
    obtain ⟨pc, memory, stack, live⟩ := select_sign_path x f.live dest
    change (execute selectSignCode x).mem = x.mem at memory
    change (execute selectSignCode x).regs.get .rsp = x.regs.get .rsp at stack
    have prep := prepare_sign x f.live
    have take : canonical ((execute signPrepare x).rip + 125#64) = true := by
      rw [prep.pc, BitVec.add_assoc]; exact dest
    have route := route_sign _ prep.live take
    have advance : BeforeOutput o (execute selectSignCode x) := by
      refine f.checkpoint.advance ?_ ?_ (fun p _ => by rw [memory])
      · change (execute [signCompare, signBranch] (execute signPrepare x)).regs.get .rbp = _
        rw [route.registers, prep.output]
      · change (execute [signCompare, signBranch] (execute signPrepare x)).regs.get .r12 = _
        rw [route.registers, prep.header]
    refine ⟨?_, stack.trans f.stack, live, advance, ?_, ?_⟩
    · change (execute selectSignCode x).rip = _ at pc
      rw [pc, f.checkpoint.header, head, f.sign, f.pc]
      by_cases agrees : callerWantsRoot a n
      · simp [callerWantsRoot] at agrees
        simp [signDestination, callerWantsRoot, agrees, BitVec.add_assoc]
      · simp [callerWantsRoot] at agrees
        simp [signDestination, callerWantsRoot, agrees, BitVec.add_assoc]
    · rw [memory, stack, f.x]
    · rw [memory, stack, f.y]
  exact ⟨_, pa.append (wrapper_in_complete ra), pb.append (wrapper_in_complete rb),
    result fa rfl, result fb headerEq.symm, by simp only [List.length_append]; omega⟩

end Crypto.BlsG1Uncompress.X86_64

