import Proofs.BlsG2Uncompress.X86SignEntry

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_one_effect zeroWord zero_word)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem one_setup_pointers (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    let out := execute site.setup s
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .r12 = s.regs.get .r12 ∧
      out.rip = s.rip + BitVec.ofNat 64 (7 + site.target.len) := by
  cases site <;> simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset,
    execute, Crypto.Poly1305.X86_64.leaWord, Crypto.ChaCha20.X86_64.fromReg, step, Cpu.stopped,
    live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc, pc, x86OneDelta]

private theorem copy_words_pointers (n : Nat) (s : Cpu) (live : s.ms = none) :
    let out := execute ((List.range n).map copyOneWord).flatten s
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .r12 = s.regs.get .r12 ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 8 * n - 2) := by
  induction n with
  | zero => simp [execute, live]
  | succ n ih =>
    let mid := execute ((List.range n).map copyOneWord).flatten s
    obtain ⟨sp, bp, running, pc⟩ := ih
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change (execute (copyOneWord n) mid).regs.get .rbx = _ ∧
      (execute (copyOneWord n) mid).regs.get .r12 = _ ∧ (execute (copyOneWord n) mid).ms = _ ∧
      (execute (copyOneWord n) mid).rip = _
    rw [copy_one_effect mid n running]
    refine ⟨?_, ?_, running, ?_⟩
    · simpa [Regs.get_set_ne] using sp
    · simpa [Regs.get_set_ne] using bp
    · change mid.rip + BitVec.ofNat 64 (2 * (if n = 0 then 3 else 4)) = _
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
      by_cases h : n = 0 <;> simp [h]
      congr 1
      omega

theorem one_replay_pointers (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    let out := execute site.code s
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .r12 = s.regs.get .r12 ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (7 + site.target.len + 46) := by
  let mid := execute site.setup s
  have ready := setup_one site base s live pc
  have start := one_setup_pointers site base s live pc
  have finish := copy_words_pointers 6 mid ready.live
  rw [OneSite.code, execute_append]
  exact ⟨finish.1.trans start.1, finish.2.1.trans start.2.1, finish.2.2.1, by
    rw [finish.2.2.2, start.2.2, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl⟩

private theorem zero_words_pointers (n : Nat) (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) :
    let out := execute (List.replicate n zeroWord).flatten s
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .r12 = s.regs.get .r12 := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, execute_append]
    let mid := execute zeroWord s
    have effect := zero_word s live zero
    have ready : mid.ms = none := by change (execute zeroWord s).ms = none; rw [effect]; exact live
    have value : mid.regs.get .rax = 0#64 := by
      change (execute zeroWord s).regs.get .rax = _
      rw [effect]; simpa [Regs.get_set_ne] using zero
    obtain ⟨sp, bp⟩ := ih mid ready value
    have firstSp : mid.regs.get .rbx = s.regs.get .rbx := by
      change (execute zeroWord s).regs.get .rbx = _
      rw [effect]; simp [Regs.get_set_ne]
    have firstBp : mid.regs.get .r12 = s.regs.get .r12 := by
      change (execute zeroWord s).regs.get .r12 = _
      rw [effect]; simp [Regs.get_set_ne]
    exact ⟨sp.trans firstSp, bp.trans firstBp⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem zero_replay_pointers (site : ZeroSite) (s : Cpu) (live : s.ms = none) :
    (execute (zeroCode site) s).regs.get .rbx = s.regs.get .rbx ∧
      (execute (zeroCode site) s).regs.get .r12 = s.regs.get .r12 := by
  let mid := execute (zeroStart site) s
  have ready := zero_start site s live
  have start : mid.regs.get .rbx = s.regs.get .rbx ∧ mid.regs.get .r12 = s.regs.get .r12 := by
    let prepared := {s with regs := s.regs.set .rcx (s.regs.get (zeroBase site) + BitVec.ofNat 64 site.offset), rip := s.rip + BitVec.ofNat 64 (zeroLength site)}
    have prepare : step ⟨.lea .q .rcx {base := some (zeroBase site), disp := BitVec.ofNat 64 site.offset}, zeroLength site⟩ s = prepared :=
      Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx (zeroBase site) _ (zeroLength site) live
    change (execute (zeroStart site) s).regs.get .rbx = _ ∧ (execute (zeroStart site) s).regs.get .r12 = _
    simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
      Crypto.HMACSHA256.X86_64.xor_accumulator _ (show prepared.ms = none from live)]
    simp (config := {decide := true}) [prepared, Regs.get_set_ne]
  have finish := zero_words_pointers site.words mid ready.2.2.2.1 ready.2.1
  rw [zeroCode, execute_append]
  exact ⟨finish.1.trans start.1, finish.2.trans start.2⟩


def zLow (s : Cpu) := execute OneSite.finiteZ.code s
def zDone (s : Cpu) := execute (zeroCode .finiteZ) (zLow s)

theorem AtOffset.z_low (h : AtOffset base OneSite.finiteZ.offset a s) :
    AtOffset base (zeroOffset .finiteZ) a (zLow s) := by
  have one := one_replay_frame .finiteZ base s h.live h.pc
  have ptr := one_replay_pointers .finiteZ base s h.live h.pc
  refine ⟨?_, one.2.2.1, one.1.trans h.stack, ptr.1.trans h.input, one.2.1.trans h.output, ptr.2.1.trans h.header⟩
  rw [zLow, one.2.2.2, h.pc, BitVec.add_assoc]; rfl

theorem AtOffset.z_done (h : AtOffset base OneSite.finiteZ.offset a s) :
    AtOffset base 0x38a a (zDone s) := by
  have j := h.z_low
  have zero := zero_replay_frame .finiteZ (zLow s) j.live
  have ptr := zero_replay_pointers .finiteZ (zLow s) j.live
  refine ⟨?_, zero_replay_live .finiteZ _ j.live, zero.1.trans j.stack, ptr.1.trans j.input,
    zero.2.trans j.output, ptr.2.trans j.header⟩
  rw [zDone, zero_replay_pc .finiteZ _ j.live, j.pc, BitVec.add_assoc]; rfl

#print axioms one_setup_pointers
#print axioms one_replay_pointers
#print axioms zero_replay_pointers
#print axioms AtOffset.z_low
#print axioms AtOffset.z_done

end Crypto.BlsG2Uncompress.X86_64
