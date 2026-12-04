import Proofs.AES128GHASH.X86.ArithmeticReplay

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses copyByte copySteps CopyPrefix copySteps_prefix copyByte_empty)
open Crypto.ChaCha20.X86_64 (execute)

theorem Replay.keeps_code {base : Val} {authority : Authority} {s out : Cpu}
    {program : List Instr} {events : List Event} (path : Replay base authority s program events out)
    (code : CodeAuthority imageBytes base authority) (present : loaded base s) : loaded base out := by
  induction path with
  | nil => exact present
  | @step s out i program events data live direction fetched shape seen grants later ih =>
    obtain ⟨effect, touch, memory, _⟩ := shape.memory_effect s s.mem data live direction seen (fun _ _ => rfl)
    apply ih
    intro j within
    have readOnly := code.separate _ (code.code j within).2
    have untouched : ¬ effect.touches (base + BitVec.ofNat 64 j) := by
      intro touched
      obtain ⟨a, member, writes, place⟩ := touch _ touched
      exact readOnly (by simpa [writes] using (grants.2 a member _ place).2)
    change UInt8.ofBitVec ((X86.step i s).mem.read (base + BitVec.ofNat 64 j)) = _
    rw [memory, effect.frame _ _ untouched]
    exact present j within

private theorem copy_site : decodeAt 0x51 = some copyByte ∧ 0x51 + copyByte.len ≤ byteLength imageBytes :=
  by decide +kernel

private theorem byte_grant {a : DataAccess} (one : a.bytes = 1) (p : Val) (within : DataByte a p) :
    p = a.address := by
  obtain ⟨j, bound, address⟩ := within
  have n : j = 0 := by omega
  subst j
  rw [address, BitVec.add_zero]

set_option maxRecDepth 8192 in
theorem replay_copy_prefix {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 0x51#64) (image : loaded base s) (code : CodeAuthority imageBytes base authority)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length n : Nat) (initial : s.regs.get .rcx = BitVec.ofNat 64 length)
    (fits : length < 2 ^ 64) (inside : n ≤ length)
    (apart : ∀ i < length, length ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rdi).toNat)
    (read : ∀ i < length, canonical (s.regs.get .rsi + BitVec.ofNat 64 i) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 i))
    (write : ∀ i < length, canonical (s.regs.get .rdi + BitVec.ofNat 64 i) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 i)) :
    ∃ events, Replay base authority s (List.replicate n copyByte) events (copySteps s n) := by
  induction n with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    let mid := copySteps s n
    obtain ⟨earlier, prefixPath⟩ := ih (by omega)
    have passed : CopyPrefix s mid length n :=
      copySteps_prefix s length n live direction initial fits apart (by omega)
    have nonempty : mid.regs.get .rcx ≠ 0#64 := by
      intro empty
      rw [passed.remaining] at empty
      have value := congrArg BitVec.toNat empty
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
      change length - n = 0 at value
      omega
    have here : mid.rip = base + 0x51#64 := passed.rip.trans pc
    have loadedMid := prefixPath.keeps_code code image
    have fetched := fetch_loaded loadedMid here (by decide) copy_site.1
    let observations : List DataAccess :=
      [⟨false, mid.regs.get .rsi, 1⟩, ⟨true, mid.regs.get .rdi, 1⟩]
    have seen : accesses mid copyByte = some observations := by
      change some (if mid.regs.get .rcx = 0#64 then [] else observations) = some observations
      rw [if_neg nonempty]
    have grants : PermittedAccesses authority mid copyByte observations := by
      refine ⟨code_fetch_grant code here copy_site.2, ?_⟩
      intro a member p touches
      have shape : a = ⟨false, mid.regs.get .rsi, 1⟩ ∨ a = ⟨true, mid.regs.get .rdi, 1⟩ := by
        simpa [observations] using member
      rcases shape with rfl | rfl
      · rw [byte_grant rfl p touches]
        change canonical (mid.regs.get .rsi) = true ∧ authority.readable (mid.regs.get .rsi)
        rw [passed.source]
        exact read n (by omega)
      · rw [byte_grant rfl p touches]
        change canonical (mid.regs.get .rdi) = true ∧ authority.writable (mid.regs.get .rdi)
        rw [passed.dest]
        exact write n (by omega)
    have dir : mid.flags.df = false := (congrArg Flags.df passed.flags).trans direction
    have one : Replay base authority mid [copyByte] [(mid.rip, copyByte, observations)] (X86.step copyByte mid) :=
      .step passed.live dir fetched (.common (.copy rfl)) seen grants (.nil _)
    rw [List.replicate_succ']
    exact ⟨_, prefixPath.append one⟩

set_option maxRecDepth 8192 in
theorem replay_rep_movsb {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 0x51#64) (image : loaded base s) (code : CodeAuthority imageBytes base authority)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : Nat) (initial : s.regs.get .rcx = BitVec.ofNat 64 length) (fits : length < 2 ^ 64)
    (apart : ∀ i < length, length ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rdi).toNat)
    (read : ∀ i < length, canonical (s.regs.get .rsi + BitVec.ofNat 64 i) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 i))
    (write : ∀ i < length, canonical (s.regs.get .rdi + BitVec.ofNat 64 i) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 i)) :
    ∃ events, Replay base authority s (List.replicate (length + 1) copyByte) events (copySteps s (length + 1)) := by
  let mid := copySteps s length
  obtain ⟨_, prefixPath⟩ := replay_copy_prefix pc image code live direction length length initial fits (by omega)
    apart read write
  have passed : CopyPrefix s mid length length :=
    copySteps_prefix s length length live direction initial fits apart (by omega)
  have ended : mid.regs.get .rcx = 0#64 := by rw [passed.remaining, Nat.sub_self]
  have here : mid.rip = base + 0x51#64 := passed.rip.trans pc
  have fetched := fetch_loaded (prefixPath.keeps_code code image) here (by decide) copy_site.1
  have observed : accesses mid copyByte = some [] := by
    change some (if mid.regs.get .rcx = 0#64 then [] else _) = some []
    rw [if_pos ended]
  have permitted : PermittedAccesses authority mid copyByte [] :=
    ⟨code_fetch_grant code here copy_site.2, fun _ h => (List.not_mem_nil h).elim⟩
  have dir : mid.flags.df = false := (congrArg Flags.df passed.flags).trans direction
  have final : Replay base authority mid [copyByte] [(mid.rip, copyByte, [])] (X86.step copyByte mid) :=
    .step passed.live dir fetched (.common (.copy rfl)) observed permitted (.nil _)
  rw [List.replicate_succ']
  exact ⟨_, prefixPath.append final⟩

#print axioms replay_rep_movsb
end AES128GHASH.X86_64
