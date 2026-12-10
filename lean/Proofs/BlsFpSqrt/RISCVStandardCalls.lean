import Proofs.BlsFpSqrt.RISCVStandardEntry

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access reg_put)
open Crypto.Keccak256 (DecodedBytes CodeLoaded decodeSequence decodedBytes instructionAt)

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.BlsFpSqrt.Standard

abbrev Site := Fin 2

def parse (off : Nat) := instructionAt (Crypto.Poly1305.RISCV64.decoded Crypto.BlsFpSqrt.Standard.riscvInstructions) off

def siteOffset (i : Site) : Nat := Crypto.BlsFpSqrt.Standard.riscvCallSites[i.val]!

def targetDelta (i : Site) : Int := if i = 0 then Crypto.BlsFpSqrt.Standard.riscvPowDelta else Crypto.BlsFpSqrt.Standard.riscvMulDelta

def calleeBase (base : Addr) (i : Site) : Addr := base + BitVec.ofInt 64 (targetDelta i)

def displacement (i : Site) : Addr := BitVec.ofInt 64 (targetDelta i - Int.ofNat (siteOffset i))

def call (i : Site) : Op := .core (.core (.jal 1#5 (displacement i)))

def callAddress (base : Addr) (i : Site) : Addr := base + BitVec.ofNat 64 (siteOffset i)

def returnAddress (base : Addr) (i : Site) : Addr := callAddress base i + 4#64

def entryState (base : Addr) (i : Site) (s : CPU) : CPU :=
  { s.put 1#5 (returnAddress base i) with pc := calleeBase base i }

set_option maxRecDepth 14000 in
private theorem exact_sites : ∀ i : Site,
    parse (siteOffset i) = some (call i) ∧
      BitVec.ofNat 64 (siteOffset i) + displacement i = BitVec.ofInt 64 (targetDelta i) := by decide +kernel

theorem call_effect (i : Site) {base : Addr} {s : CPU} (pc : s.pc = callAddress base i) :
    (call i).step s = entryState base i s := by
  have target : s.pc + displacement i = calleeBase base i := by
    rw [pc, callAddress, BitVec.add_assoc, (exact_sites i).2, calleeBase]
  change { s.put 1#5 (s.pc + 4#64) with pc := s.pc + displacement i } = _
  rw [target, pc]
  rfl

theorem call_bytes (i : Site) :
    Nonempty (DecodedBytes decodeChunk Op.width Crypto.BlsFpSqrt.Standard.riscvInstructions 0 (siteOffset i) (call i)) := by
  have h := (exact_sites i).1
  unfold parse instructionAt at h
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, selected, op⟩ := Option.bind_eq_some_iff.mp found
  have exactEntry : entry = (siteOffset i, call i) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj op)
  have member := List.mem_of_find?_eq_some selected
  rw [exactEntry] at member
  exact decodedBytes scanned member

end Crypto.BlsFpSqrt.RISCV64.Standard
