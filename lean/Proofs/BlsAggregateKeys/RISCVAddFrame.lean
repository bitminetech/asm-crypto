import Proofs.BlsAggregateKeys.RISCVAddEntry
import Proofs.BlsFpFromBytes64.RISCVWindows

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1AddAffine (inputRegion source)
open Crypto.BlsG1AddAffine.RISCV64 (extent poolRegion stackRegion oneRegion SailPlacement ReadWindow)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

set_option maxRecDepth 20000
set_option maxHeartbeats 4600000

def anchor (s : CPU) := addAnchor s s.pc

structure AdditionImage (s : CPU) : Prop where
  placed : BlsG1AddAffine.RISCV64.Placed (anchor s) s
  windows : ∀ i : BlsG1AddAffine.RISCV64.Image, RAMWindow (i.addr (anchor s)) (byteLength i.bytes + 2)
  valid : ∀ op, (poolRegion (anchor s) op).Valid
  aligned : ∀ op, (poolRegion (anchor s) op).base.toNat % 8 = 0
  readable : ∀ op p, (poolRegion (anchor s) op).Contains p → s.mem.canRead p 1 = true
  modulus : ∀ op, readWords s.mem (poolRegion (anchor s) op).base = modulusWords
  inverse : s.mem.read64 ((poolRegion (anchor s) .mul).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

variable {s : Session} {t : Position} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Session.low_aligned (s : Session) : (layoutAt s.cpu).low.toNat % 16 = 0 := by
  change (s.cpu.reg 2#5 - 496#64).toNat % 16 = 0
  have room := s.res.room
  have align := s.res.stackAlign
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by omega)]
  omega

theorem Adding.areas_at (a : Adding s i k p q t) :
    AddRegions (layoutAt s.cpu) 240 (stackRegion t.cpu) (BlsG1AddAffine.RISCV64.layout t.cpu) := by
  have eq : stackRegion t.cpu = addStack s.cpu := by
    change (⟨t.cpu.reg 2#5-1408#64,1408⟩ : Region) = _
    rw [a.active.stack,add_area];rfl
  rw [eq];exact a.areas

theorem Adding.one (a : Adding s i k p q t) : oneRegion t.cpu = oneLiteral s.cpu.pc := by
  rw [oneRegion,a.pc]
  change (⟨s.cpu.pc + BitVec.ofInt 64 (-13488) + 37696#64,48⟩ : Region) = _
  rw [BitVec.add_assoc];rfl

theorem Adding.pool (a : Adding s i k p q t) (op) :
    poolRegion t.cpu op = poolRegion (anchor s.cpu) op := by
  cases op <;> simp only [poolRegion,a.pc,anchor,addAnchor]

theorem Adding.addr (a : Adding s i k p q t) (j : BlsG1AddAffine.RISCV64.Image) :
    j.addr t.cpu = j.addr (anchor s.cpu) := by
  cases j <;> simp only [BlsG1AddAffine.RISCV64.Image.addr,a.pc,anchor,addAnchor]

theorem Adding.code (a : Adding s i k p q t) (j) (x) (hit : (extent t.cpu j).Contains x) :
    (sc s.cpu).shared x := by
  unfold extent at hit
  rw [a.addr] at hit
  exact .inl (.inr (.inl ⟨j,hit⟩))

theorem Adding.constant (a : Adding s i k p q t) (op) (x) (hit : (poolRegion t.cpu op).Contains x) :
    (sc s.cpu).shared x :=
  .inl (.inr (.inr (.inl ⟨op,a.pool op ▸ hit⟩)))

def addScope (t : Position) := BlsG1AddAffine.RISCV64.scopeAt t.cpu

theorem Adding.exclusive (a : Adding s i k p q t) (x : Addr) (hit : (addScope t).exclusive x) :
    (sc s.cpu).exclusive x :=
  .inl (hit.elim (a.areas_at.output_area x) (a.areas_at.stack_area x))

theorem Adding.protected (a : Adding s i k p q t) (x : Addr) (hit : (addScope t).protected x) :
    (sc s.cpu).protected x := by
  rcases hit with (⟨j,c⟩| (⟨op,u⟩|one) | ⟨⟨side,src⟩,_⟩) | dst
  · exact .inl (a.code j _ c)
  · exact .inl (a.constant op _ u)
  · exact .inl (.inl (.inr (.inr (.inr (a.one ▸ one)))))
  · exact .inr (.inl (a.areas_at.input_area side x src))
  · exact .inr (a.exclusive x dst)

def Adding.place (a : Adding s i k p q t) (r : AdditionImage s.cpu) :
    SailPlacement t.cpu (addScope t) where
  held := ⟨fun j n hn => .inl (.inl ⟨j,caller_region_contains_offset (extent t.cpu j)
    (by unfold extent;rw [a.addr];exact (r.windows j).noWrap) n hn⟩)⟩
  code := fun j => by rw [a.addr];exact r.windows j
  data := fun x hit => s.res.ram x (a.protected x hit)

theorem Adding.placed (a : Adding s i k p q t) (r : AdditionImage s.cpu) :
    BlsG1AddAffine.RISCV64.Placed t.cpu t.cpu := by
  have cells (j : BlsG1AddAffine.RISCV64.Image) (n) (hn : n < byteLength j.bytes + 2) :
      t.cpu.mem.cells (j.addr (anchor s.cpu) + BitVec.ofNat 64 n) =
        s.cpu.mem.cells (j.addr (anchor s.cpu) + BitVec.ofNat 64 n) :=
    a.active.running.static _ (.inl (.inr (.inl ⟨j,caller_region_contains_offset (extent (anchor s.cpu) j)
      (r.windows j).noWrap n hn⟩)))
  constructor
  · intro j
    rw [a.addr]
    intro n hn
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j n (by omega)))).trans (r.placed.image j n hn)
  · intro j
    rw [a.addr]
    exact (canExec_cells_eq _ _ _ _ (cells j)).trans (r.placed.exec j)
  · intro j
    rw [a.addr]
    exact r.placed.even j

end Crypto.BlsAggregateKeys.RISCV64
