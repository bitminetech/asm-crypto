import Proofs.KzgValidateG1.X86Admission
import Proofs.KzgValidateG1.X86Front

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded tailScan scan_tail scan_observations_equal)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsKeyValidatePoint.X86_64 (SamePublic)

local instance (a : BlsFpNeg.FieldElement) : Decidable (isInfinity a) := by
  unfold isInfinity
  infer_instance

def headCPU (s : Cpu) : Cpu := execute headerDecision (execute capture s)

def scanTrace (base : Val) (s : Cpu) : List Event :=
  observations tailScan (headCPU s) ++ tailEvents (base + 66#64)

def frontTrace (base : Val) (s : Cpu) : List Event :=
  (captureEvents base (s.regs.get .rsp) ++ headerEvents (base + 20#64) (s.regs.get .rdi)) ++
  (if (callerEncoded s)[0] = 192 then scanTrace base s else [])

structure Routed (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if isInfinity (callerEncoded s) then 75#64 else 257#64)
  input : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  live : t.ms = none
  mem : t.mem = pushedMemory s 6
  header : (callerEncoded s)[0] = 192 →
    (headCPU s).rip = base + 29#64 ∧ (headCPU s).regs.get .rbx = s.regs.get .rdi ∧
      (headCPU s).ms = none

private theorem header_byte (m : Mem) (p : Val) :
    m.readSize .b p = 192 ↔ UInt8.ofBitVec (m.read p) = 192 := by
  have width : ∀ n : Fin 256, (BitVec.ofNat 8 n.val).zeroExtend 64 = 192#64 ↔
      UInt8.ofBitVec (BitVec.ofNat 8 n.val) = 192 := by decide +kernel
  let b := m.read p
  have h := width ⟨b.toNat, b.isLt⟩
  simpa [b, Mem.readSize, Mem.readN, Size.bytes, BitVec.zeroExtend] using h

theorem routed {adx : Bool} {base : Val} {s : Cpu} {actual : Authority}
    (r : Resources adx base s actual) :
    ∃ t, LinkedReplay (family adx base) (authority adx base s actual) s (frontTrace base s) t ∧
      Routed base s t := by
  let rights := authority adx base s actual
  let a := execute capture s
  let b := headCPU s
  have cap := capture_effect s r.live
  have start := capture_path r.pc r.ownCode r.wrapper.code r.live (capture_access r.wrapper)
  have atHead : a.rip = base + 20#64 := cap.pc.trans (by rw [r.pc])
  have codeAfter := start.keeps_code ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ r.ownCode
  have atInput (j : Nat) (bound : j < 48) :
      (callerInput s).Contains (s.regs.get .rdi + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ r.inputValid j bound
  have headerRead : canonical (a.regs.get .rbx) = true ∧ rights.readable (a.regs.get .rbx) := by
    rw [cap.input]
    have inside : (callerInput s).Contains (s.regs.get .rdi) := by simpa using atInput 0 (by decide)
    have owns : readAt adx base s (s.regs.get .rdi) := .inr (.inr (.inl inside))
    exact ⟨r.canonical _ owns.protected, r.read _ owns, owns.protected⟩
  have branchExec : canonical (base + 257#64) = true := by
    have h := caller_region_contains_offset (imageRegion adx base) r.imageValid 257
      (by cases adx <;> decide +kernel : 257 < Crypto.Keccak256.byteLength (bytes adx))
    exact r.canonical _ (.inl (.inl (.inl h)))
  obtain ⟨head, he⟩ := header_path a atHead codeAfter r.wrapper.code cap.live headerRead branchExec
  have captures := start.append head
  rw [cap.input] at captures
  have protectedInput (j : Nat) (bound : j < 48) :
      b.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j) = s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j) :=
    captures.keeps_unwritable _ (fun w => r.separated _ w.2 (.inr (.inr (.inl (atInput j bound)))))
  have bytesAt (u : Cpu) (ptr : Val) (same : ∀ j < 48, u.mem.read (ptr + BitVec.ofNat 64 j) =
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j)) :
      BlsG1Uncompress.ARM64.readMemoryBytes (byteView u.mem) ptr = callerEncoded s := by
    apply Vector.ext
    intro j bound
    simp only [callerEncoded, BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, Crypto.X86_64.byteView_read]
    exact congrArg UInt8.ofBitVec (same j bound)
  have test : a.mem.readSize .b (a.regs.get .rbx) = 192 ↔ (callerEncoded s)[0] = 192 := by
    have aByte : a.mem.read (s.regs.get .rdi) = b.mem.read (s.regs.get .rdi) := congrArg (fun m : Mem => m.read (s.regs.get .rdi)) he.memory.symm
    rw [header_byte, cap.input, aByte]
    have h : b.mem.read (s.regs.get .rdi) = s.mem.read (s.regs.get .rdi) := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using protectedInput 0 (by decide)
    rw [h]
    change UInt8.ofBitVec (s.mem.read (s.regs.get .rdi)) = 192 ↔ _
    simp only [callerEncoded, BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero, Crypto.X86_64.byteView_read]
  have ptrB : b.regs.get .rbx = s.regs.get .rdi := by change (execute headerDecision a).regs.get .rbx = _; rw [he.registers, cap.input]
  have outB : b.regs.get .rbp = s.regs.get .rsi := by change (execute headerDecision a).regs.get .rbp = _; rw [he.registers, cap.outputSaved]
  have spB : b.regs.get .rsp = s.regs.get .rsp - 56#64 := by change (execute headerDecision a).regs.get .rsp = _; rw [he.registers, cap.stack]
  have memB : b.mem = pushedMemory s 6 := he.memory.trans cap.memory
  by_cases header : (callerEncoded s)[0] = 192
  · have pass := test.mpr header
    have scanPC : b.rip = base + 29#64 := by
      change (execute headerDecision a).rip = _
      rw [he.pc, if_pos pass, atHead, BitVec.add_assoc]; rfl
    have scanInput (j : Nat) (bound : j < 48) :
        canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧ rights.readable (b.regs.get .rbx + BitVec.ofNat 64 j) := by
      rw [ptrB]
      have owns : readAt adx base s _ := .inr (.inr (.inl (atInput j bound)))
      exact ⟨r.canonical _ owns.protected, r.read _ owns, owns.protected⟩
    have codeB := captures.keeps_code ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ r.ownCode
    obtain ⟨_, scan, seen⟩ := scan_linked_from_permissions adx b scanPC codeB r.wrapper.code he.live scanInput
    have scanned := scan_tail b he.live
    have scanRun := seen ▸ scan
    let c := execute tailScan b
    have tailPC : c.rip = base + 66#64 := by rw [scanned.pc, scanPC, BitVec.add_assoc]; rfl
    have codeC := scanRun.keeps_code ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ codeB
    obtain ⟨tail, te⟩ := tail_path c tailPC codeC r.wrapper.code scanned.live branchExec
    have encoded := bytesAt b (b.regs.get .rbx) (fun j bound => ptrB.symm ▸ protectedInput j bound)
    have accept : c.regs.get .rax = 0 ↔ isInfinity (callerEncoded s) := by
      change (execute tailScan b).regs.get .rax = 0#64 ↔ _
      rw [tail_scan_agrees b he.live, encoded]
      exact ⟨fun h => ⟨header, h⟩, fun h => h.2⟩
    have next : (execute tailDecision c).rip = base + (if isInfinity (callerEncoded s) then 75#64 else 257#64) := by
      rw [te.pc, tailPC]
      by_cases h : isInfinity (callerEncoded s)
      · rw [if_pos h, if_pos (accept.mpr h), BitVec.add_assoc]; rfl
      · rw [if_neg h, if_neg (fun z => h (accept.mp z)), BitVec.add_assoc]; rfl
    refine ⟨_, ?_, ⟨next, ?_, ?_, ?_, te.live, te.memory.trans (scanned.memory.trans memB), fun _ => ⟨scanPC, ptrB, he.live⟩⟩⟩
    · simpa only [frontTrace, header, if_true, scanTrace] using captures.append (scanRun.append tail)
    · rw [te.registers, scanned.input, ptrB]
    · rw [te.registers, scanned.output, outB]
    · rw [te.registers, scanned.stack, spB]
  · have reject := fun h => header (test.mp h)
    have no : ¬isInfinity (callerEncoded s) := fun h => header h.1
    have next : b.rip = base + (if isInfinity (callerEncoded s) then 75#64 else 257#64) := by
      change (execute headerDecision a).rip = _
      rw [he.pc, if_neg no, if_neg reject, atHead, BitVec.add_assoc]; rfl
    exact ⟨b, by simpa only [frontTrace, if_neg header, List.append_nil] using captures,
      ⟨next, ptrB, outB, spB, he.live, memB, fun h => (header h).elim⟩⟩

end Crypto.KzgValidateG1.X86_64

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.KzgValidateG1.X86_64
open Crypto.Poly1305.X86_64 (move)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded tailScan scan_observations_equal)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsKeyValidatePoint.X86_64 (SamePublic)

def callTrace (base sp : Val) : List Event :=
  [(base + 257#64, move .rdi .rbx, []), (base + 260#64, move .rsi .rbp, []),
   (base + 263#64, pointCall, [⟨true, sp - 64#64, 8⟩])]

theorem route_delegate {adx base s t actual} (r : Resources adx base s actual)
    (front : LinkedReplay (family adx base) (authority adx base s actual) s (frontTrace base s) t)
    (facts : Routed base s t) (no : ¬isInfinity (callerEncoded s)) :
    ∃ u, LinkedReplay (family adx base) (authority adx base s actual) s
      (frontTrace base s ++ callTrace base (s.regs.get .rsp)) u ∧ Entered base s u ∧
      u.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q
        (s.regs.get .rsp - 64#64) (pointLink base) := by
  have pc : t.rip = base + 257#64 := by rw [facts.pc, if_neg no]
  have stack p (hit : DataByte ⟨true, t.regs.get .rsp - 8#64, 8⟩ p) :
      canonical p = true ∧ (authority adx base s actual).writable p := by
    obtain ⟨j, fits, rfl⟩ := hit
    change j < 8 at fits
    have addr : t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
        (workStack s).base + BitVec.ofNat 64 (2504 + j) := by
      rw [facts.stack]
      unfold workStack
      simp only [BitVec.ofNat_add]
      bv_omega
    change canonical (_ + BitVec.ofNat 64 j) = true ∧ _
    rw [addr]
    exact r.wrapper.write _ (caller_region_contains_offset _ (work_valid r.room) _ (by change 2504 + j < 2568; omega))
  obtain ⟨jump, entry⟩ := call_point t pc (front.keeps_code
    ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ r.ownCode) r.wrapper.code facts.live stack r.wrapper.target
  let u := step pointCall (execute pointArgs t)
  have sp : u.regs.get .rsp = s.regs.get .rsp - 64#64 := by rw [entry.stack, facts.stack]; bv_omega
  have mem : u.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q
      (s.regs.get .rsp - 64#64) (pointLink base) := by rw [entry.link, facts.mem, facts.stack, BitVec.sub_sub]; rfl
  have link : u.mem.readSize .q (u.regs.get .rsp) = pointLink base := by
    rw [mem, sp, Crypto.X86_64.read64_write64]
  have push : t.regs.get .rsp - 8#64 = s.regs.get .rsp - 64#64 := by rw [facts.stack]; bv_omega
  rw [push] at jump
  exact ⟨u, front.append jump, ⟨entry.pc, entry.live, sp, entry.input.trans facts.input,
    entry.output.trans facts.output, link⟩, mem⟩

end Crypto.KzgValidateG1.X86_64
