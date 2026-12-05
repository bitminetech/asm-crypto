import Proofs.BlsFpPow.RISCVControl

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU Access reg_put)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes CodeLoaded decodeSequence decodedBytes instructionAt)

abbrev Site := Fin 6

def siteOffset (i : Site) : Nat := riscvCallSites[i.val]!

def calleeBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMulDelta

def displacement (i : Site) : Addr := BitVec.ofInt 64 (riscvMulDelta - Int.ofNat (siteOffset i))

def call (i : Site) : Op := .core (.core (.core (.jal 1#5 (displacement i))))

def callAddress (base : Addr) (i : Site) : Addr := base + BitVec.ofNat 64 (siteOffset i)

def returnAddress (base : Addr) (i : Site) : Addr := callAddress base i + 4#64

def entryState (base : Addr) (i : Site) (s : CPU) : CPU :=
  { s.put 1#5 (returnAddress base i) with pc := calleeBase base }

set_option maxRecDepth 14000 in
private theorem exact_sites : ∀ i : Site,
    parse (siteOffset i) = some (call i) ∧
      BitVec.ofNat 64 (siteOffset i) + displacement i = BitVec.ofInt 64 riscvMulDelta := by decide +kernel

theorem call_effect (i : Site) {base : Addr} {s : CPU} (pc : s.pc = callAddress base i) :
    (call i).step s = entryState base i s := by
  have target : s.pc + displacement i = calleeBase base := by
    rw [pc, callAddress, BitVec.add_assoc, (exact_sites i).2, calleeBase]
  change { s.put 1#5 (s.pc + 4#64) with pc := s.pc + displacement i } = _
  rw [target, pc]
  rfl

theorem call_bytes (i : Site) :
    Nonempty (DecodedBytes decodeChunk Op.width riscvInstructions 0 (siteOffset i) (call i)) := by
  have h := (exact_sites i).1
  unfold parse instructionAt at h
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, selected, op⟩ := Option.bind_eq_some_iff.mp found
  have exactEntry : entry = (siteOffset i, call i) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj op)
  have member := List.mem_of_find?_eq_some selected
  rw [exactEntry] at member
  exact decodedBytes scanned member

theorem call_actual_execution {base : Addr} {s : CPU} {m : Machine} (i : Site)
    (pc : s.pc = callAddress base i)
    (native : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base riscvInstructions)
    (placement : ChunkCodePlacement riscvInstructions base s.mem)
    (memory : OperandMemory s ((call i).accesses s)) (board : ScalarBoard m) (initial : StateAgrees m s) :
    ∃ ast next, decodeFetched m (instructionBits s.mem s.pc) = some (4, .ok ast m) ∧
      project (4, ast) = some (call i) ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (entryState base i s) ∧ SystemRegistersAgree m next := by
  obtain ⟨bytes⟩ := call_bytes i
  obtain ⟨ast, next, decoded, projected, step, related, sys⟩ := fetched_retires bytes pc native placement memory board initial
  exact ⟨ast, next, decoded, projected, step, (call_effect i pc) ▸ related, sys⟩

end Crypto.BlsFpPow.RISCV64
