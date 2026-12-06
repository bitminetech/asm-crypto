import Proofs.KzgCellChallenge.X86Control
import Proofs.KzgCellChallenge.X86Resources
import Proofs.KzgChallenge.X86Ready

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.Challenge.X86_64 (one_access)
open Crypto.Keccak256 (byteLength)

theorem code_length (image : Image) : byteLength (chunks image) = 299 := by
  cases image <;> decide +kernel

theorem canonical_text {image : Image} {base : Val} (c : Invocation image base)
    {off : Nat} (inside : off < 299) : canonical (base + BitVec.ofNat 64 off) = true :=
  (c.wrapper_authority.code off (code_length image ▸ inside)).1

theorem ready_none {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {i : Instr} {off : Nat} {tail : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 299)
    (live : s.ms = none) (access : observes s i = some [])
    (later : Ready c.authority (step i s) tail) :
    Ready c.authority s (i :: tail) :=
  ⟨live, ⟨[], access, code_byte c pc (code_length image ▸ fits), by simp⟩, later⟩

theorem ready_read_word {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {i : Instr} {off : Nat} {tail : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 299)
    (live : s.ms = none) {r : Region} (member : r ∈ shared c.request (codeRegions image base c.cpu))
    (slot : Nat) (room : slot + 8 ≤ r.bytes)
    (access : observes s i = some [⟨false, r.base + BitVec.ofNat 64 slot, 8⟩])
    (later : Ready c.authority (step i s) tail) : Ready c.authority s (i :: tail) :=
  ⟨live, ⟨_, access, one_access (code_byte c pc (code_length image ▸ fits))
    (readable_word c member slot room)⟩, later⟩

theorem ready_write_word {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {i : Instr} {off : Nat} {tail : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 299)
    (live : s.ms = none) {r : Region}
    (member : r ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu))
    (slot : Nat) (room : slot + 8 ≤ r.bytes)
    (access : observes s i = some [⟨true, r.base + BitVec.ofNat 64 slot, 8⟩])
    (later : Ready c.authority (step i s) tail) : Ready c.authority s (i :: tail) :=
  ⟨live, ⟨_, access, one_access (code_byte c pc (code_length image ▸ fits))
    (writable_word c member slot room)⟩, later⟩

theorem guard_ready {image : Image} {base : Val} (c : Invocation image base)
    (loop : Loop) (s : Cpu) (pc : s.rip = base + BitVec.ofNat 64 loop.head) (live : s.ms = none) :
    Ready c.authority s loop.guard := by
  let cmp : Instr := ⟨.bin .cmp .q (.reg .r15) (.reg loop.limit), 3⟩
  let jcc : Instr := ⟨.jcc .ae (BitVec.ofNat 64 (loop.stop - (loop.head + 5))), 2⟩
  let checked := step cmp s
  have cmpEffect := step_cmp_reg_reg (len := 3) .q .r15 loop.limit live
  have next : checked.rip = base + BitVec.ofNat 64 (loop.head + 3) := by
    change (step ⟨.bin .cmp .q (.reg .r15) (.reg loop.limit), 3⟩ s).rip = _
    rw [cmpEffect, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have alive : checked.ms = none := congrArg Cpu.ms cmpEffect |>.trans live
  change Ready c.authority s [cmp, jcc]
  apply ready_none c pc (by cases loop <;> decide) live rfl
  exact ready_none c next (by cases loop <;> decide) alive rfl trivial

theorem reset_ready {image : Image} {base : Val} (c : Invocation image base)
    (s : Cpu) (pc : s.rip = base + 179#64) (live : s.ms = none) :
    Ready c.authority s resetCode :=
  ready_none c (off := 179) pc (by decide) live rfl trivial

end Crypto.Kzg.CellChallenge.X86_64
