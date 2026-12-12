import Proofs.KzgFrPow.ARMPublicProduct
import Proofs.KzgFrPow.ARMPublicLatch
import Proofs.KzgFrPow.ARMLoop

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Poly1305.ARM64 (decodeAt fragment_replay checkStraightLine_permitted)

attribute [local irreducible] Product.result squareCopied

structure RoundReady (base : Word) (e : ExponentWords) (s : State) (i : Nat) : Prop where
  state : RoundState base e s
  pc : s.pc = base + 0x7c#64
  count : s.readReg64 .x21 = BitVec.ofNat 64 i
  canonical : acc s < modulus
  inputCanonical : original s < modulus

theorem RoundReady.prefix {base : Word} {e : ExponentWords} {s : State} {i : Fin 256}
    (r : RoundReady base e s i.val) : RoundPrefix base e s (roundTest e s i.val) i.val :=
  round_prefix r.state r.pc i.isLt r.count r.canonical

theorem RoundReady.body {base : Word} {e : ExponentWords} {s : State} {i : Fin 256}
    (r : RoundReady base e s i.val) : BodyResult base e s (afterBit e s i.val) i.val :=
  iteration_body r.state r.pc i.isLt r.count r.canonical r.inputCanonical

private theorem paired_prefix {base : Word} {e : ExponentWords} {s t : State} {i : Fin 256}
    (a : RoundReady base e s i.val) (b : RoundReady base e t i.val)
    (sameStack : s.sp = t.sp) (sameExponent : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ events, events.length = 227 ∧ LinkedExecution (imageAt base) s events (roundTest e s i.val) ∧
      LinkedExecution (imageAt base) t events (roundTest e t i.val) := by
  obtain ⟨ev, n, left, right⟩ := Product.square.paired a.pc b.pc a.state b.state sameStack a.canonical b.canonical
  obtain ⟨squaredS, _, atS, _⟩ := Product.square.step a.state a.pc a.canonical
  obtain ⟨squaredT, _, atT, _⟩ := Product.square.step b.state b.pc b.canonical
  have pcS : (Product.square.result s).pc = base + 0x8c#64 := by rw [atS, a.pc, BitVec.add_assoc]; rfl
  have pcT : (Product.square.result t).pc = base + 0x8c#64 := by rw [atT, b.pc, BitVec.add_assoc]; rfl
  obtain ⟨tests, length, bitS, bitT⟩ := BitSite.round.paired_test i pcS pcT squaredS.state.code squaredT.state.code
    (squaredS.sp.trans (sameStack.trans squaredT.sp.symm))
    (squaredS.exponent.trans (sameExponent.trans squaredT.exponent.symm))
    (squaredS.index.trans a.count) (squaredT.index.trans b.count)
    squaredS.state.exponent squaredT.state.exponent squaredS.state.live squaredT.state.live
  exact ⟨ev ++ tests, by rw [List.length_append, n, length], left.append bitS, right.append bitT⟩

private theorem paired_copy {base : Word} {e : ExponentWords} {s t : State}
    (a : RoundState base e s) (b : RoundState base e t) (pcS : s.pc = base + 0xb0#64)
    (pcT : t.pc = base + 0xb0#64) (stack : s.sp = t.sp) :
    ∃ events, events.length = 4 ∧ LinkedExecution (imageAt base) s events (squareCopied s) ∧
      LinkedExecution (imageAt base) t events (squareCopied t) := by
  have readS : Crypto.P256.ModAdd.ARM64.ReadBlock s.mem (s.sp + 64#64) := a.memory.readable 64 (by decide)
  have readT : Crypto.P256.ModAdd.ARM64.ReadBlock t.mem (t.sp + 64#64) := b.memory.readable 64 (by decide)
  have write (u : State) (r : RoundState base e u) : Crypto.P256.ModAdd.ARM64.WriteBlock u.mem u.sp := by
    simpa only [slot, activeScratch, Crypto.HMACSHA256.regionSlice, BitVec.add_zero] using
      r.memory.writable 0 (by decide)
  have outS := copy_square s a.aligned readS (write s a)
  have outT := copy_square t b.aligned readT (write t b)
  have status (u : State) : (squareCopied u).status = u.status := by unfold squareCopied squareLoaded; rfl
  obtain ⟨ev, left⟩ := fragment_replay copy_square_fetched pcS a.code ((congrArg State.status outS).trans ((status s).trans a.live))
  obtain ⟨_, right⟩ := fragment_replay copy_square_fetched pcT b.code ((congrArg State.status outT).trans ((status t).trans b.live))
  have pub : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, stack, fun _ h => (List.not_mem_nil h).elim⟩
  have same := (replay_public left right pub (by intro h; contradiction) (by decide +kernel)).1
  exact ⟨ev, left.event_count, outS ▸ replay_linked (routine := Image.power) left
    (checkStraightLine_permitted copy_square_fetched), outT ▸ same.symm ▸ replay_linked (routine := Image.power) right
      (checkStraightLine_permitted copy_square_fetched)⟩

private theorem paired_skip {base : Word} {e : ExponentWords} {s t : State}
    (a : RoundState base e s) (b : RoundState base e t) (pcS : s.pc = base + 0xac#64)
    (pcT : t.pc = base + 0xac#64) (stack : s.sp = t.sp) :
    ∃ events, events.length = 1 ∧ LinkedExecution (imageAt base) s events (execute skipCopy s) ∧
      LinkedExecution (imageAt base) t events (execute skipCopy t) := by
  have sameObs : instructionObservation skipCopy s = instructionObservation skipCopy t := by
    change (⟨s.pc, s.pc + 20#64, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + 20#64, t.sp, t.sp, []⟩
    rw [pcS, pcT, stack]
  have effect (u : State) : (execute skipCopy u).status = u.status := by rw [skip_copy_step]; rfl
  have decoded : decodeAt powerImage 0xac = some skipCopy := by decide +kernel
  have left := pure_fetched skip_copy_pure pcS (by decide) decoded a.code a.live ((effect s).trans a.live)
  have right := pure_fetched skip_copy_pure pcT (by decide) decoded b.code b.live ((effect t).trans b.live)
  exact ⟨_, rfl, left, by rw [sameObs]; exact right⟩

def roundCount (e : ExponentWords) (i : Nat) : Nat := if e.value.testBit i then 453 else 233

private theorem paired_body {base : Word} {e : ExponentWords} {s t : State} {i : Fin 256}
    (a : RoundReady base e s i.val) (b : RoundReady base e t i.val)
    (sameStack : s.sp = t.sp) (sameExponent : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ events, events.length + 2 = roundCount e i.val ∧ LinkedExecution (imageAt base) s events (afterBit e s i.val) ∧
      LinkedExecution (imageAt base) t events (afterBit e t i.val) := by
  let testS := roundTest e s i.val
  let testT := roundTest e t i.val
  obtain ⟨ev, bound, left, right⟩ := paired_prefix a b sameStack sameExponent
  have first := a.prefix
  have second := b.prefix
  have stack : testS.sp = testT.sp := first.sp.trans (sameStack.trans second.sp.symm)
  cases bit : e.value.testBit i.val
  · have pcS : testS.pc = base + 0xb0#64 := by simpa [bit] using first.pc
    have pcT : testT.pc = base + 0xb0#64 := by simpa [bit] using second.pc
    obtain ⟨tail, length, endS, endT⟩ := paired_copy first.state second.state pcS pcT stack
    rw [afterBit, afterBit, if_neg (by simp [bit]), if_neg (by simp [bit])]
    exact ⟨ev ++ tail, by simp [List.length_append, bound, length, roundCount, bit], left.append endS, right.append endT⟩
  · have pcS : testS.pc = base + 0x9c#64 := by simpa [bit] using first.pc
    have pcT : testT.pc = base + 0x9c#64 := by simpa [bit] using second.pc
    have canS : original testS < modulus := first.baseValue ▸ a.inputCanonical
    have canT : original testT < modulus := second.baseValue ▸ b.inputCanonical
    obtain ⟨child, length, productS, productT⟩ := Product.multiply.paired pcS pcT first.state second.state stack canS canT
    obtain ⟨timesS, _, atS, _⟩ := Product.multiply.step first.state pcS canS
    obtain ⟨timesT, _, atT, _⟩ := Product.multiply.step second.state pcT canT
    have positionS : (Product.multiply.result testS).pc = base + 0xac#64 := by rw [atS, pcS, BitVec.add_assoc]; rfl
    have positionT : (Product.multiply.result testT).pc = base + 0xac#64 := by rw [atT, pcT, BitVec.add_assoc]; rfl
    obtain ⟨skip, one, endS, endT⟩ := paired_skip timesS.state timesT.state positionS positionT
      (timesS.sp.trans (stack.trans timesT.sp.symm))
    rw [afterBit, afterBit, if_pos bit, if_pos bit]
    exact ⟨(ev ++ child) ++ skip, by simp [List.length_append, bound, length, one, roundCount, bit],
      (left.append productS).append endS, (right.append productT).append endT⟩

theorem paired_round {base : Word} {e : ExponentWords} {s t : State} {i : Fin 256}
    (a : RoundReady base e s i.val) (b : RoundReady base e t i.val)
    (stack : s.sp = t.sp) (exponent : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ events, events.length = roundCount e i.val ∧ LinkedExecution (imageAt base) s events (iteration e s i.val) ∧
      LinkedExecution (imageAt base) t events (iteration e t i.val) := by
  obtain ⟨front, bound, left, right⟩ := paired_body a b stack exponent
  have beforeS := a.body
  have beforeT := b.body
  obtain ⟨tail, length, lastS, lastT⟩ := LatchSite.round.paired i beforeS.site beforeT.site
    (beforeS.sp.trans (stack.trans beforeT.sp.symm)) beforeS.index beforeT.index beforeS.state.code beforeT.state.code
    beforeS.state.live beforeT.state.live
  exact ⟨front ++ tail, by simpa only [List.length_append, length] using bound, left.append lastS, right.append lastT⟩

end Crypto.Kzg.FrPow.ARM64
