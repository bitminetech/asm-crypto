import Proofs.X25519.X86TopStep
import Proofs.X25519.X86LeafTransfer

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.X25519.Invert.X86_64
  (LinkedReplay LinkedForm shiftByCL testLowBit multiplyOffset mulInstructions shift_data test_data)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.ARM64.Imported (DataAccess address_reconstruct)

private theorem inverse_fetched {base : Val} {scope : BorrowScope} {s : Cpu} {i : Instr}
    (found : Crypto.X25519.Invert.X86_64.fetch (inverseBase base) s = some i)
    (held : ∀ j < byteLength Crypto.X25519.Invert.X86_64.instructions,
      scope.protected (inverseBase base + BitVec.ofNat 64 j)) : LinkedFetch base scope s i := by
  intro m same
  apply Fetched.inverse
  unfold Crypto.X25519.Invert.X86_64.fetch at found ⊢
  let off := (s.rip - inverseBase base).toNat
  change (Crypto.X25519.Invert.X86_64.decodeAt off).bind _ = _ at found ⊢
  cases atSite : Crypto.X25519.Invert.X86_64.decodeAt off with
  | none => rw [atSite] at found; contradiction
  | some decoded =>
    obtain ⟨site⟩ := Crypto.X25519.Invert.X86_64.decoded_bytes atSite
    have size := congrArg byteLength site.partition
    have start : off = byteLength site.before := by simpa using site.address
    have fit : off + decoded.len ≤ byteLength Crypto.X25519.Invert.X86_64.instructions := by
      rw [start, ← site.size]
      simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at size ⊢
      omega
    have bytes : fetchBytes (fun p => UInt8.ofBitVec (m.read p)) s.rip decoded.len =
        fetchBytes (fun p => UInt8.ofBitVec (s.mem.read p)) s.rip decoded.len := by
      apply congrArg List.toArray
      apply List.map_congr_left
      intro j hj
      have pc := address_reconstruct (inverseBase base) s.rip
      have belongs : scope.protected (s.rip + BitVec.ofNat 64 j) := by
        rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact held _ (by have := List.mem_range.mp hj; omega)
      exact congrArg UInt8.ofBitVec (same _ belongs)
    change Crypto.X25519.Invert.X86_64.decodeChunk
      (fetchBytes (fun p => UInt8.ofBitVec (m.read p)) s.rip decoded.len) = some i
    rw [bytes]
    simpa only [atSite, Option.bind_some] using found

private theorem inverses_share_multiply (base : Val) :
    inverseBase base + BitVec.ofNat 64 multiplyOffset = workAddress base (.mul .temp .x2 .temp) := by
  unfold inverseBase workAddress
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem inverse_effect {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : LinkedForm i) (live : s.ms = none) (seen : localAccesses s i = some data) :
    SafeEffect s i data := by
  cases form with
  | localInstruction localForm => exact local_effect localForm live seen
  | directCall disp shape =>
    subst i
    by_cases canonicalTarget : canonical (s.rip + 5#64 + disp) = true
    · change some [⟨true, s.regs.get .rsp - 8#64, 8⟩] = some data at seen
      obtain rfl := Option.some.inj seen
      exact direct_effect s disp live canonicalTarget
    · refine ⟨?_, ?_⟩
      · simp [step, Cpu.stopped, live, Cpu.halt, canonicalTarget, Crypto.X86_64.platformState]
      intro m _
      refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]
  | variableShift shape =>
    subst i
    refine ⟨?_, ?_⟩
    · have direction (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
        (Flags.shiftFlags .shr .q x y count cf overflow af f).df = f.df := rfl
      by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
        simp [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
          Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, direction, Crypto.X86_64.platformState]
    intro m _
    refine ⟨.none, fun _ h => h.elim, (shift_data s live).2.2.2, ?_⟩
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, MemoryEffect.apply]
  | testByte shape =>
    subst i
    refine ⟨?_, ?_⟩
    · simp [testLowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
        Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult,
        Crypto.X86_64.platformState]
    intro m _
    refine ⟨.none, fun _ h => h.elim, (test_data s live).2.2.2, ?_⟩
    simp [testLowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]
  | roundBranch shape =>
    subst i
    exact local_effect (.scalar ⟨.branch .ge (-72#64), rfl⟩) live seen

theorem of_inverse {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {events : List Event} (run : LinkedReplay (inverseBase base) a s events out)
    (bodyHeld : ∀ j < byteLength Crypto.X25519.Invert.X86_64.instructions,
      scope.protected (inverseBase base + BitVec.ofNat 64 j))
    (mulHeld : ∀ j < byteLength mulInstructions,
      scope.protected (workAddress base (.mul .temp .x2 .temp) + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s events out := by
  induction run with
  | nil => exact .nil _
  | @step before final instr tail data live found form observed grants _ rest =>
    have linked : LinkedFetch base scope before instr := by
      cases found with
      | invert hit => exact inverse_fetched hit bodyHeld
      | multiply hit =>
        rw [inverses_share_multiply] at hit
        exact fun _ same => .mul ((Crypto.Poly1305.X86_64.fetch_agrees same mulHeld).trans hit)
    exact .cons ⟨live, linked, observed_site observed, grants, inverse_effect form live observed⟩ rest

end Crypto.X25519.Ladder.X86_64
