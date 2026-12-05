import Proofs.KzgFrPow.X86InitialMemory
import Proofs.KzgFrPow.X86PublicScan
import Proofs.KzgFrPow.WordLayout
import Proofs.KzgFrInverse.X86PublicLoop

noncomputable section

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.Kzg.FrInverse.X86_64
open Crypto.Kzg.FrInverse (decodeValue encodeValue encode_decodeValue encode_one one_words_value oneWords encoded_canonical bitsFromHigh appendBit)
open Crypto.Kzg.FrMul (x86ModulusOffset)
open Crypto.Kzg.FrMul.X86_64 (poolRegion constantWord correctionConstants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def originalFr (s : Cpu) : Fr := decodeValue (readLimbs s.mem (inputArea s).base).value

theorem Invocation.initial_stack {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    roundStack (initialized c.cpu) = innerFrame c.cpu ∧
      accumulator (initialized c.cpu) = (accumulatorSlot c.cpu).base ∧
      copyAddress (initialized c.cpu) = (copySlot c.cpu).base := by
  have frame := (setup_pointers c.pc c.live).scanSP
  refine ⟨?_, frame, ?_⟩
  · change (⟨(initialized c.cpu).regs.get .rsp - 48#64, 112⟩ : Region) = innerFrame c.cpu
    rw [frame]
    change (⟨(totalStack c.cpu).base + 48#64 - 48#64, 112⟩ : Region) = ⟨(totalStack c.cpu).base + 0#64, 112⟩
    rw [BitVec.add_sub_cancel, BitVec.add_zero]
  · change (initialized c.cpu).regs.get .rsp + 32#64 = _
    rw [frame]
    change (totalStack c.cpu).base + 48#64 + 32#64 = (totalStack c.cpu).base + 80#64
    rw [BitVec.add_assoc]
    rfl

theorem Invocation.initial_words {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (readLimbs (initialized c.cpu).mem (accumulator (initialized c.cpu))).value = encodeValue Fr.one ∧
      (readLimbs (initialized c.cpu).mem (copyAddress (initialized c.cpu))).value = encodeValue (originalFr c.cpu) := by
  refine ⟨?_, ?_⟩
  · rw [c.initial_stack.2.1, c.initial_values.1, one_words_value, encode_one]
  · have address := c.initial_stack.2.2
    have copy := c.initial_values.2
    have vals : (readLimbs (initialized c.cpu).mem (copyAddress (initialized c.cpu))).value =
        (readLimbs c.cpu.mem (inputArea c.cpu).base).value :=
      (congrArg (fun p => (readLimbs (initialized c.cpu).mem p).value) address).trans
        (congrArg Crypto.P256.ModAdd.Words.value copy)
    exact vals.trans (encode_decodeValue (readLimbs c.cpu.mem (inputArea c.cpu).base).value c.canonicalInput).symm

theorem Invocation.initial_word {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope)
    (r : Region) (valid : r.Valid) (apart : (totalStack c.cpu).Disjoint r) (off : Nat) (fit : off + 8 ≤ r.bytes) :
    (initialized c.cpu).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) :=
  read64_in_region r valid off fit (fun p inside => c.initial_memory p (fun hit => apart p ⟨hit, inside⟩))

def exponentAt (s : Cpu) : ExponentWords :=
  .ofNat (readLimbs s.mem (exponentArea s).base).value

theorem exponent_at_word (s : Cpu) (i : Fin 4) :
    s.mem.readSize .q ((exponentArea s).base + BitVec.ofNat 64 (8 * i.val)) = (exponentAt s).word i.val := by
  have word := value_limb (readLimbs s.mem (exponentArea s).base) i.val i.isLt
  rw [Crypto.X86_64.byteView_read64 s.mem]
  fin_cases i <;> simpa [exponentAt, ExponentWords.ofNat, limbAt, Crypto.P256.ModAdd.X86_64.readLimbs] using word.symm

set_option maxRecDepth 8192 in
theorem Invocation.initial_resources {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    RoundResources base c.authority (initialized c.cpu) (exponentAt c.cpu) := by
  let s := initialized c.cpu
  have setup := setup_pointers c.pc c.live
  have trace := c.power_prefix
  have stack : roundStack s = Crypto.HMACSHA256.regionSlice (totalStack c.cpu) 0 112 := c.initial_stack.1
  have input := c.initial_words
  have put (p : Val) (h : (roundStack s).Contains p) : (totalStack c.cpu).Contains p :=
    c.inside_stack 0 112 (by decide) p (stack ▸ h)
  have span : (roundStack s).Valid := stack.symm ▸ c.slice_valid 0 112 (by decide)
  have pool (off : Nat) (fit : off + 8 ≤ 40) : constantWord s (multiplyAddress base) off =
      constantWord c.cpu (multiplyAddress base) off := by
    unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact c.initial_word (poolRegion (multiplyAddress base)) c.poolExtent c.stackPool off fit
  have regs : (⟨s.regs.get .rbp, 32⟩ : Region) = exponentArea c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) setup.scanExp
  have memory : RoundMemory base c.authority s := by
    refine ⟨span, fun p h => c.stackRead p (put p h), fun p h => c.stackWrite p (put p h),
      c.poolExtent, fun p h => c.stackPool p ⟨put p h.1, h.2⟩, c.poolRead, ?_, ?_,
      input.1.symm ▸ encoded_canonical Fr.one, input.2.symm ▸ encoded_canonical (originalFr c.cpu)⟩
    · unfold correctionConstants
      rw [pool 0 (by decide), pool 8 (by decide), pool 16 (by decide), pool 24 (by decide)]
      exact c.modulusMatches
    · exact (pool 32 (by decide)).trans c.inverseMatches
  refine ⟨setup.scanLive, memory, trace.keeps_code (c.codeAccess .power) (c.code .power), c.codeAccess .power,
    trace.keeps_code c.productAccess c.product, c.productAccess, regs.symm ▸ c.expExtent,
    regs.symm ▸ c.expRead, fun p h => c.stackExp p ⟨put p h.1, regs ▸ h.2⟩, ?_⟩
  intro i
  change s.mem.readSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8 * i.val)) = _
  rw [show s.regs.get .rbp = _ from setup.scanExp]
  exact (c.initial_word _ c.expExtent c.stackExp (8 * i.val) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (exponent_at_word c.cpu i)

def answer (s : Cpu) : Nat := encodeValue (Fr.powNat (originalFr s) (exponentAt s).value)
def roundStart (s : Cpu) : Cpu := scanned (exponentAt s) 256 (initialized s)
def bodyOutput (s : Cpu) : Cpu := runRoundsFor (exponentAt s) (rounds (exponentAt s).value 256) (roundStart s)
def bodyEvents (s : Cpu) : List Event :=
  scanEvents (exponentAt s) 256 (initialized s) ++ loopEventsFor (exponentAt s) (rounds (exponentAt s).value 256) (roundStart s)

structure BodyResult (base : Val) (auth : Authority) (s : Cpu) : Prop where
  trace : LinkedReplay base auth (initialized s) (bodyEvents s) (bodyOutput s)
  resources : RoundResources base auth (bodyOutput s) (exponentAt s)
  frame : RoundFrame (initialized s) (bodyOutput s)
  pc : (bodyOutput s).rip = powerBase base + 0xe0#64
  stack : (bodyOutput s).regs.get .rsp = (accumulatorSlot s).base
  destination : (bodyOutput s).regs.get .rbx = (outputArea s).base
  value : (readLimbs (bodyOutput s).mem (accumulatorSlot s).base).value = answer s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.body {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : BodyResult base c.authority c.cpu := by
  let s := initialized c.cpu
  let e := exponentAt c.cpu
  let t := roundStart c.cpu
  let n := rounds e.value 256
  have table := scan_for c.initial_resources (setup_pointers c.pc c.live).scanPC 255 (by decide) (setup_pointers c.pc c.live).scanIndex
  have fitted : e.value < 2 ^ 256 := limbs_fit (readLimbs c.cpu.mem (exponentArea c.cpu).base)
  have decoded : (bitsFromHigh e.value n).foldl appendBit 0 = e.value := scanned_bits e.value fitted
  have pc : t.rip = powerBase base + (if n = 0 then 0xe0#64 else 0xa1#64) := table.pc
  have held : t.regs.get .rsp = (accumulatorSlot c.cpu).base := table.frame.stack.trans (setup_pointers c.pc c.live).scanSP
  have dst : t.regs.get .rbx = (outputArea c.cpu).base := table.frame.output.trans (setup_pointers c.pc c.live).scanDst
  have copy : (readLimbs t.mem (copyAddress t)).value = encodeValue (originalFr c.cpu) := by
    rw [show t.mem = s.mem from table.frame.memory, show copyAddress t = copyAddress s from congrArg (· + 32#64) table.frame.stack]
    exact c.initial_words.2
  have one : (readLimbs t.mem (accumulator t)).value = encodeValue (Fr.powNat (originalFr c.cpu) 0) := by
    rw [show t.mem = s.mem from table.frame.memory, show accumulator t = accumulator s from table.frame.stack,
      Fr.powNat_zero]
    exact c.initial_words.1
  have stable : RoundFrame s t := fun p _ => congrArg (fun m => (Crypto.X86_64.byteView m).cells p) table.frame.memory
  by_cases zero : n = 0
  · have out : bodyOutput c.cpu = t := by
      change runRoundsFor e n t = _
      rw [zero, runRoundsFor]
    have events : bodyEvents c.cpu = scanEvents e 256 s := by
      change scanEvents e 256 s ++ loopEventsFor e n t = _
      rw [zero, loopEventsFor, List.append_nil]
    have value : (readLimbs t.mem (accumulatorSlot c.cpu).base).value = answer c.cpu := by
      have same : 0 = e.value := by rw [zero, bitsFromHigh, List.foldl_nil] at decoded; exact decoded
      change (readLimbs t.mem (accumulatorSlot c.cpu).base).value = encodeValue (Fr.powNat (originalFr c.cpu) e.value)
      rw [← held, ← same]
      exact one
    have path : LinkedReplay base c.authority s (bodyEvents c.cpu) (bodyOutput c.cpu) := by
      rw [out, events]
      exact table.trace
    refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [out]
    · exact table.resources
    · exact stable
    · rw [pc, if_pos zero]
    · exact held
    · exact dst
    · exact value
  · have sum : n - 1 + 1 = n := by omega
    have bound : n ≤ 256 := rounds_le e.value 256
    have entry : t.rip = powerBase base + 0xa1#64 := by rw [pc, if_neg zero]
    have count := table.count (show 0 < n from Nat.pos_of_ne_zero zero)
    have steps := table.resources.loop (n - 1) (by omega) entry count (originalFr c.cpu) 0 copy one
    let out := runRoundsFor e (n - 1 + 1) t
    have output : bodyOutput c.cpu = out := by
      change runRoundsFor e n t = runRoundsFor e (n - 1 + 1) t
      rw [sum]
    have events : bodyEvents c.cpu = scanEvents e 256 s ++ loopEventsFor e (n - 1 + 1) t := by
      change scanEvents e 256 s ++ loopEventsFor e n t = _
      rw [sum]
    have sp : out.regs.get .rsp = (accumulatorSlot c.cpu).base := steps.stack.trans held
    have value : (readLimbs out.mem (accumulatorSlot c.cpu).base).value = answer c.cpu := by
      have numeric := steps.exponent
      have consumed : (bitsFromHigh e.value (n - 1 + 1)).foldl appendBit 0 = e.value := by
        rw [sum]
        exact decoded
      rw [consumed] at numeric
      rw [← sp]
      exact numeric
    have path : LinkedReplay base c.authority s (bodyEvents c.cpu) (bodyOutput c.cpu) := by
      rw [output, events]
      exact table.trace.append steps.trace
    refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [output]
    · exact steps.resources
    · exact stable.trans steps.frame table.frame.stack
    · exact steps.pc
    · exact sp
    · exact steps.destination.trans dst
    · exact value

end Crypto.Kzg.FrPow.X86_64
