import Proofs.KzgBatchInverse.ARMAscend

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_outside_delta caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)
open Crypto.Kzg.FrInverse (oneWords one_words_value encode_one)

theorem saved_frame (s : State) (space : (layoutAt s).Good) :
    Outside (layoutAt s).savedArea s.mem (frameMem s 96#64) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  exact writeWords_outside _ _ _ 12 p delta

theorem saved_outside (s : State) (room : (layoutAt s).Good) :
    Outside (layoutAt s).area s.mem (savedMemory s) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  exact fun p hp => saved_frame s room p (fun h => hp (room.inside _ _ fits p h))

def Context.one (c : Context) : Region := ⟨oneAddress c.base,32⟩

theorem literal_at (c : Context) : Crypto.Kzg.FrPow.ARM64.oneRegion (Inversion.powerAt c.inv) = c.one := by
  change Region.mk ((c.inv + BitVec.ofInt 64 (Crypto.Kzg.FrInverse.Qualified.arm64PowerDelta)) +
    BitVec.ofNat 64 (Crypto.Kzg.FrPow.arm64OneOffset)) 32 = _
  unfold Context.inv receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

variable {c : Context} {s : State}

theorem Ready.oneValid (h : Ready c s) : c.one.Valid := by
  rw [← literal_at]
  exact h.tables.oneValid

theorem Ready.oneApart (h : Ready c s) : c.one.Disjoint c.frame.product := by
  rw [← literal_at]
  exact flip_disjoint (disjoint_part h.tables.oneAway h.layout.good.blocks.2.2.2.1)

theorem Ready.oneValue (h : Ready c s) : residue (view s) c.one.base = encodeValue Fr.one := by
  rw [← literal_at,encode_one,← one_words_value]
  exact congrArg (fun w => w.value) h.tables.oneValue

theorem Ready.oneRead (h : Ready c s) : ∀ p, c.one.Contains p →
    s.mem.canRead p 1 = true := by
  rw [← literal_at]
  exact h.tables.readOne

theorem Layout.length_read (h : Layout c.req c.frame) :
    (savedMemory c.entry).read64 c.req.size.base = BitVec.ofNat 64 c.req.count := by
  have same : ∀ p, c.req.size.Contains p → (savedMemory c.entry).cells p = (view c.entry).cells p :=
    fun p hp => saved_outside c.entry h.good p (h.apart.2 p (.inr hp))
  have eq := load_same c.req.size h.valid.length 0 (by change 0 + 8 ≤ 8;decide) same
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at eq
  rw [eq]
  change _ = BitVec.ofNat 64 ((view c.entry).read64 c.req.size.base).toNat
  simp

end Crypto.Kzg.BatchInverse.ARM64
