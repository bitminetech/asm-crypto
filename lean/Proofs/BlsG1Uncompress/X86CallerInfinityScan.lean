import Proofs.BlsG1Uncompress.X86CallerInfinityHeader

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (tailAllZero)

def callerTailValid (s : Cpu) : Bool := tailAllZero (packBytes (callerEncoded s)) 1

def callerInfinityStores (s : Cpu) := execute tailDecision (execute tailScan (infinityHeaderState s))

theorem caller_infinity_scan_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (infinity : (callerHeaderState a).regs.get .r12 &&& 64#64 ≠ 0#64)
    (good : (callerHeaderState a).regs.get .r12 = 192#64) :
    ∃ es, let target := if callerTailValid a then 0x70#64 else 0x3ea#64
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a es (callerInfinityStores a) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b es (callerInfinityStores b) ∧
      BeforeInfinity a (callerInfinityStores a) ∧ BeforeInfinity b (callerInfinityStores b) ∧
      (callerInfinityStores a).rip = base + target ∧ (callerInfinityStores b).rip = base + target ∧ es.length ≤ 100 := by
  obtain ⟨_, pa, pb, fa, fb, pcA, pcB, prefixCount⟩ :=
    caller_infinity_header_paired left right stackEq inputEq header compressed infinity
  simp only [good, if_true] at pcA pcB
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  let s := infinityHeaderState a
  let t := infinityHeaderState b
  have ca : ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rbx) = callerEncoded a := by
    rw [fa.input]; exact caller_encoding_preserved left pa
  have cb : ARM64.readMemoryBytes (byteView t.mem) (t.regs.get .rbx) = callerEncoded b := by
    rw [fb.input]; exact caller_encoding_preserved right pb
  have target := caller_wrapper_target left 0x3ea (by cases fast <;> decide +kernel)
  obtain ⟨_, ea, eb, sa, sb, ta, tb, eqPC, scanCount⟩ := profile_paired_scan_and_tail fast s t pcA pcB
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB fa.live fb.live (by rw [fa.input, fb.input, inputEq])
    (fun j h => by rw [fa.input]; exact ⟨(caller_read_input left j h).1, (caller_read_input left j h).2.1⟩)
    (fun j h => by rw [fb.input]; exact ⟨(caller_read_input right j h).1, (caller_read_input right j h).2.1⟩)
    (by rw [ca, cb, encoded]) target
  have scanned {o u v w : Cpu} (f : BeforeInfinity o u) (scan : Scanned u v) (route : TailRouted v w) :
      BeforeInfinity o w := by
    refine ⟨f.checkpoint.advance ?_ ?_ ?_, ?_, ?_, route.live⟩
    · rw [route.registers, scan.output]
    · rw [route.registers, scan.header]
    · intro p _
      rw [route.memory, scan.memory]
    · rw [route.registers, scan.stack, f.stack]
    · rw [route.registers, scan.input, f.input]
  have pc : (callerInfinityStores a).rip = base + (if callerTailValid a then 0x70#64 else 0x3ea#64) := by
    have zero := scanned_infinity_bytes s fa.live
    rw [ca] at zero
    change (execute tailScan s).regs.get .rax = 0#64 ↔ callerTailValid a = true at zero
    have arrival {u v w : Cpu} {ok : Bool} (scan : Scanned u v) (route : TailRouted v w)
        (pos : u.rip = base + 0x42#64) (h : v.regs.get .rax = 0#64 ↔ ok = true) :
        w.rip = base + (if ok then 0x70#64 else 0x3ea#64) := by
      have z : v.regs.get .rax = (0 : Val) ↔ ok = true := h
      rw [route.pc, scan.pc, pos]
      simp only [z]
      cases ok <;> simp [BitVec.add_assoc]
    exact arrival sa ta pcA zero
  exact ⟨_, pa.append (wrapper_in_complete ea), pb.append (wrapper_in_complete eb), scanned fa sa ta,
    scanned fb sb tb, pc, eqPC.symm.trans pc, by simp only [List.length_append, prefixCount, scanCount]; decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64

