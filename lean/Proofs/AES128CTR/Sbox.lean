import Reference.AES128CTR
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace Crypto.AES128CTR

/-- Plane i stores bit i of each byte, with one byte per lane. -/
abbrev Planes (width : Nat) := Fin 8 → BitVec width

def laneBit (word : BitVec width) (lane : Nat) : BitVec 1 :=
  BitVec.ofBool (word.getLsbD lane)

def atLane (planes : Planes width) (lane : Nat) : Planes 1 :=
  fun i => laneBit (planes i) lane

def bytePlanes (byte : UInt8) : Planes 1 :=
  fun i => laneBit byte.toBitVec i.val

def laneByte (planes : Planes 1) : UInt8 :=
  UInt8.ofBitVec ((BitVec.ofBoolListLE (List.ofFn fun i => (planes i).getLsbD 0)).setWidth 8)

theorem laneByte_bit (planes : Planes 1) (i : Nat) (inside : i < 8) :
    (laneByte planes).toBitVec.getLsbD i = (planes ⟨i, inside⟩).getLsbD 0 := by
  have length : i < (List.ofFn fun j : Fin 8 => (planes j).getLsbD 0).length := by simpa
  simp only [laneByte, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem length, List.getElem_ofFn,
    Option.getD_some, inside, decide_true, Bool.true_and]

def timesX (a : Planes width) : Planes width :=
  (#v[a 7, a 0 ^^^ a 7, a 1, a 2 ^^^ a 7, a 3 ^^^ a 7, a 4, a 5, a 6]).get

def square (a : Planes width) : Planes width :=
  (#v[a 0 ^^^ a 4 ^^^ a 6, a 4 ^^^ a 6 ^^^ a 7, a 1 ^^^ a 5,
    a 4 ^^^ a 5 ^^^ a 6 ^^^ a 7, a 2 ^^^ a 4 ^^^ a 7, a 5 ^^^ a 6,
    a 3 ^^^ a 5, a 6 ^^^ a 7]).get

def multiplyStep (a : Planes width) (coefficient : BitVec width) (r : Planes width) : Planes width :=
  fun i => timesX r i ^^^ (a i &&& coefficient)

def multiply (a b : Planes width) : Planes width :=
  ([7, 6, 5, 4, 3, 2, 1, 0] : List (Fin 8)).foldl
    (fun r i => multiplyStep a (b i) r) (fun _ => 0)

def inverse (a : Planes width) : Planes width :=
  let x2 := square a
  let x3 := multiply x2 a
  let x12 := square (square x3)
  let x15 := multiply x12 x3
  let x240 := square (square (square (square x15)))
  multiply (multiply x240 x12) x2

def affine (a : Planes width) : Planes width := fun i =>
  let x := a i ^^^ a (i + 4) ^^^ a (i + 5) ^^^ a (i + 6) ^^^ a (i + 7)
  if (0x63#8).getLsbD i.val then ~~~x else x

def substitute (a : Planes width) : Planes width :=
  affine (inverse a)

@[simp] theorem laneBit_zero (lane : Nat) :
    laneBit (0 : BitVec width) lane = 0 := by
  simp [laneBit]

@[simp] theorem laneBit_xor (a b : BitVec width) (lane : Nat) :
    laneBit (a ^^^ b) lane = laneBit a lane ^^^ laneBit b lane := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i = 0 := by omega
  subst i
  simp [laneBit]

@[simp] theorem laneBit_and (a b : BitVec width) (lane : Nat) :
    laneBit (a &&& b) lane = laneBit a lane &&& laneBit b lane := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i = 0 := by omega
  subst i
  simp [laneBit]

theorem laneBit_not (a : BitVec width) (lane : Nat) (inside : lane < width) :
    laneBit (~~~a) lane = ~~~laneBit a lane := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i = 0 := by omega
  subst i
  simp [laneBit, inside]

theorem atLane_timesX (a : Planes width) (lane : Nat) :
    atLane (timesX a) lane = timesX (atLane a lane) := by
  funext i
  fin_cases i <;> simp [atLane, timesX, Vector.get]

theorem atLane_square (a : Planes width) (lane : Nat) :
    atLane (square a) lane = square (atLane a lane) := by
  funext i
  fin_cases i <;> simp [atLane, square, Vector.get]

theorem atLane_multiplyStep (a r : Planes width) (coefficient : BitVec width) (lane : Nat) :
    atLane (multiplyStep a coefficient r) lane =
      multiplyStep (atLane a lane) (laneBit coefficient lane) (atLane r lane) := by
  funext i
  have times := congrFun (atLane_timesX r lane) i
  simp only [atLane] at times
  simp only [atLane, multiplyStep, laneBit_xor, laneBit_and, times]

private theorem atLane_multiplyFold (indices : List (Fin 8)) (a b r : Planes width) (lane : Nat) :
    atLane (indices.foldl (fun acc i => multiplyStep a (b i) acc) r) lane =
      indices.foldl (fun acc i => multiplyStep (atLane a lane) (atLane b lane i) acc) (atLane r lane) := by
  induction indices generalizing r with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, atLane_multiplyStep]
    rfl

theorem atLane_multiply (a b : Planes width) (lane : Nat) :
    atLane (multiply a b) lane = multiply (atLane a lane) (atLane b lane) := by
  unfold multiply
  rw [atLane_multiplyFold]
  congr 1
  funext i
  exact laneBit_zero lane

theorem atLane_inverse (a : Planes width) (lane : Nat) :
    atLane (inverse a) lane = inverse (atLane a lane) := by
  simp only [inverse, atLane_multiply, atLane_square]

theorem atLane_affine (a : Planes width) {lane : Nat} (inside : lane < width) :
    atLane (affine a) lane = affine (atLane a lane) := by
  funext i
  by_cases constant : (0x63#8).getLsbD i.val = true
  · simp only [atLane, affine, if_pos constant, laneBit_not _ _ inside, laneBit_xor]
  · simp only [atLane, affine, if_neg constant, laneBit_xor]

theorem atLane_substitute (a : Planes width) {lane : Nat} (inside : lane < width) :
    atLane (substitute a) lane = substitute (atLane a lane) := by
  rw [substitute, atLane_affine _ inside, atLane_inverse, substitute]

theorem bytePlanes_laneByte (a : Planes 1) : bytePlanes (laneByte a) = a := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have zero : j = 0 := by omega
  subst j
  simp only [bytePlanes, laneBit, BitVec.getLsbD_ofBool, decide_true, Bool.true_and,
    laneByte_bit _ _ i.isLt]

theorem every_byte {p : UInt8 → Bool}
    (checked : (List.range 256).all fun n => p n.toUInt8) (b : UInt8) : p b = true := by
  have member : b.toNat ∈ List.range 256 := List.mem_range.mpr b.toNat_lt
  simpa using (List.all_eq_true.mp checked) _ member

def xorPlanes (a b : Planes width) : Planes width :=
  fun i => a i ^^^ b i

theorem laneByte_xorPlanes (a b : Planes 1) :
    laneByte (xorPlanes a b) = laneByte a ^^^ laneByte b := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, laneByte_bit _ _ inside,
    laneByte_bit _ _ inside, laneByte_bit _ _ inside]
  exact BitVec.getLsbD_xor

theorem laneByte_bytePlanes (b : UInt8) : laneByte (bytePlanes b) = b := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [laneByte_bit _ _ inside]
  simp only [bytePlanes, laneBit, BitVec.getLsbD_ofBool, decide_true, Bool.true_and]

private def chooseByte (b : UInt8) (i : Fin 8) (word : UInt8) : UInt8 :=
  if b.toBitVec.getLsbD i.val then word else 0

private def squareByte (a : UInt8) : UInt8 :=
  chooseByte a 0 0x01 ^^^ chooseByte a 1 0x04 ^^^ chooseByte a 2 0x10 ^^^
  chooseByte a 3 0x40 ^^^ chooseByte a 4 0x1b ^^^ chooseByte a 5 0x6c ^^^
  chooseByte a 6 0xab ^^^ chooseByte a 7 0x9a

private def rotateByte (a : UInt8) (distance : Nat) : UInt8 :=
  UInt8.ofBitVec (a.toBitVec.rotateLeft distance)

private def affineByte (a : UInt8) : UInt8 :=
  a ^^^ rotateByte a 1 ^^^ rotateByte a 2 ^^^ rotateByte a 3 ^^^ rotateByte a 4 ^^^ 0x63

private def mulByte (a b : UInt8) : UInt8 :=
  ([7, 6, 5, 4, 3, 2, 1, 0] : List (Fin 8)).foldl
    (fun r i => EthLib.Cryptography.Aes.xtimes r ^^^ chooseByte b i a) 0

set_option maxRecDepth 8192 in
theorem laneByte_timesX (a : Planes 1) :
    laneByte (timesX a) = EthLib.Cryptography.Aes.xtimes (laneByte a) := by
  have check (b : UInt8) : laneByte (timesX (bytePlanes b)) = EthLib.Cryptography.Aes.xtimes b :=
    beq_iff_eq.mp (every_byte (p := fun x =>
      laneByte (timesX (bytePlanes x)) == EthLib.Cryptography.Aes.xtimes x) (by decide +kernel) b)
  simpa only [bytePlanes_laneByte] using check (laneByte a)

set_option maxRecDepth 8192 in
private theorem laneByte_square (a : Planes 1) : laneByte (square a) = squareByte (laneByte a) := by
  have check (b : UInt8) : laneByte (square (bytePlanes b)) = squareByte b :=
    beq_iff_eq.mp (every_byte (p := fun x =>
      laneByte (square (bytePlanes x)) == squareByte x) (by decide +kernel) b)
  simpa only [bytePlanes_laneByte] using check (laneByte a)

set_option maxRecDepth 8192 in
private theorem laneByte_affine (a : Planes 1) : laneByte (affine a) = affineByte (laneByte a) := by
  have check (b : UInt8) : laneByte (affine (bytePlanes b)) = affineByte b :=
    beq_iff_eq.mp (every_byte (p := fun x =>
      laneByte (affine (bytePlanes x)) == affineByte x) (by decide +kernel) b)
  simpa only [bytePlanes_laneByte] using check (laneByte a)

private theorem laneByte_select (a b : Planes 1) (i : Fin 8) :
    laneByte (fun j => a j &&& b i) = chooseByte (laneByte b) i (laneByte a) := by
  have projection := congrFun (bytePlanes_laneByte b) i
  change BitVec.ofBool ((laneByte b).toBitVec.getLsbD i.val) = b i at projection
  unfold chooseByte
  revert projection
  cases ((laneByte b).toBitVec.getLsbD i.val) <;> intro projection <;> rw [← projection]
  · have zero : (fun j => a j &&& (0 : BitVec 1)) = (fun _ => 0) := by
      funext j
      simp
    change laneByte (fun j => a j &&& (0 : BitVec 1)) = 0
    rw [zero]
    rfl
  · have one : (fun j => a j &&& (1 : BitVec 1)) = a := by
      funext j
      exact BitVec.and_allOnes
    change laneByte (fun j => a j &&& (1 : BitVec 1)) = laneByte a
    rw [one]

private theorem laneByte_multiplyFold (indices : List (Fin 8)) (a b acc : Planes 1) :
    laneByte (indices.foldl (fun r i => multiplyStep a (b i) r) acc) =
      indices.foldl (fun r i => EthLib.Cryptography.Aes.xtimes r ^^^ chooseByte (laneByte b) i (laneByte a))
        (laneByte acc) := by
  induction indices generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    change laneByte (xorPlanes (timesX acc) (fun j => a j &&& b i)) = _
    rw [laneByte_xorPlanes, laneByte_timesX, laneByte_select]

private theorem laneByte_multiply (a b : Planes 1) : laneByte (multiply a b) = mulByte (laneByte a) (laneByte b) := by
  unfold multiply mulByte
  rw [laneByte_multiplyFold]
  rfl

private def substituteByte (a : UInt8) : UInt8 :=
  let x2 := squareByte a
  let x3 := mulByte x2 a
  let x12 := squareByte (squareByte x3)
  let x15 := mulByte x12 x3
  let x240 := squareByte (squareByte (squareByte (squareByte x15)))
  affineByte (mulByte (mulByte x240 x12) x2)

private theorem laneByte_substitute (a : Planes 1) : laneByte (substitute a) = substituteByte (laneByte a) := by
  simp only [substitute, inverse, laneByte_affine, laneByte_square, laneByte_multiply, substituteByte]

/-- Intermediate powers for the 256 byte inputs, from x² through x²⁵⁴.
They are only evaluation witnesses. The kernel checks each operation and the
resulting affine transform against the pinned S-box. -/
private def sboxPowers : Array (BitVec 88) := #[
  0x0000000000000000000000, 0x0101010101010101010101, 0x8de8c26336392fab400804, 0xf6c7392fd36635a1550f05,
  0xcb1d35c2633639b3ab4010, 0x522436392fd366f7a15511, 0x7bb62fd36635c2d19c7814, 0xd1dfb3ab4008ef9e826b15,
  0xe8664008ef4a1dc2633640, 0x4f8208ef4a1de8db897f41, 0x29891de8b3ab403bd59e44, 0xc00736392fd366292bd145,
  0xb0500101010101500ced50, 0xe10c01010101010cedb051, 0xe5b536392fd36660cd7554, 0xc7a24a1de8b3ab37382e55,
  0x744a6635c26336e8b3ab1b, 0xb47c6336392fd353f7a11a, 0xaadb4a1de8b3ab323bd51f, 0x4b8bab4008ef4a826bd91e,
  0x99f9392fd366352bd19c0b, 0x2b7fe8b3ab4008d59e820a, 0x60ae1de8b3ab40382ed20f, 0x5f53392fd36635cd75ca0e,
  0x580ac26336392f3d2d295b, 0x3fdfb3ab4008ef9e826b5a, 0xfd8cc26336392fb553f75f, 0xccefd36635c2631de8b35e,
  0xff731de8b3ab40df8b854b, 0x40634a1de8b3ab392fd34a, 0xeedfb3ab4008ef9e826b4f, 0xb26fef4a1de8b373323b4e,
  0x3ac2ef4a1de8b336392f6c, 0x6eaf4008ef4a1d34c3626d, 0x5a8208ef4a1de8db897f68, 0xf1f3b3ab4008efd2673469,
  0x5538b3ab4008efaf42f27c, 0x4d4a6635c26336e8b3ab7d, 0xa832e8b3ab40088b859278, 0xc9fc6336392fd3c760cd79,
  0xc1f72fd36635c275ca8c2c, 0x0a9e4008ef4a1d6fdb892d, 0x98a1d36635c263ca8c7c28, 0x158208ef4a1de8db897f29,
  0x3053392fd36635cd75ca3c, 0x44d5ab4008ef4a926fdb3d, 0xa2292fd36635c2bb440a38, 0xc240392fd36635ef4a1d39,
  0x2cca35c2633639fcb55377, 0x452bd36635c263440a1576, 0x92b536392fd36660cd7573, 0x6c39e8b3ab4008d3663572,
  0xf39c35c26336391507f967, 0x394a6635c26336e8b3ab66, 0x66b36336392fd34008ef63, 0x423d36392fd366b6a8bb62,
  0xf22d392fd36635a8bb4437, 0x35ab36392fd36608ef4a36, 0x202fb3ab4008ef6635c233, 0x6f53392fd36635cd75ca32,
  0x77b536392fd36660cd7527, 0xbb3bb3ab4008ef85926f26, 0x59a3ab4008ef4a6734c323, 0x196bef4a1de8b3897fdf22,
  0x1dd3ab4008ef4a35c263ab, 0xfe9e4008ef4a1d6fdb89aa, 0x37bb6635c2633678263daf, 0x670736392fd366292bd1ae,
  0x2ddb4a1de8b3ab323bd5bb, 0x31156336392fd32d292bba, 0xf53d36392fd366b6a8bbbf, 0x696708ef4a1de8a2ae43be,
  0xa70736392fd366292bd1eb, 0x64854008ef4a1d6bd973ea, 0xabc2ef4a1de8b336392fef, 0x13d94a1de8b3ab7fdf8bee,
  0x54cdd36635c2630f16fcfb, 0x25ab36392fd36608ef4afa, 0xe99208ef4a1de8d97332ff, 0x097fe8b3ab4008d59e82fe,
  0xedb00101010101b0500cb0, 0x5c500101010101500cedb1, 0x05556635c263368c7c24b4, 0xcaa3ab4008ef4a6734c3b5,
  0x4cfc6336392fd3c760cda0, 0x24f2ef4a1de8b3623738a1, 0x87db4a1de8b3ab323bd5a4, 0xbfa8d36635c2639c7826a5,
  0x18292fd36635c2bb440af0, 0x3ec34a1de8b3ab43f3a3f1, 0x227fe8b3ab4008d59e82f4, 0xf04435c2633639263d2df5,
  0x51ed0101010101edb050e0, 0xec500101010101500cede1, 0x61082fd36635c24a1de8e4, 0x17ca35c2633639fcb553e5,
  0x16d24008ef4a1df2a2aec7, 0x5ee8c26336392fab4008c6, 0xaf266336392fd3f9b6a8c3, 0xd3e8c26336392fab4008c2,
  0x49731de8b3ab40df8b85d7, 0xa64208ef4a1de8c36237d6, 0x36efd36635c2631de8b3d3, 0x43d16635c263360a1507d2,
  0xf49e4008ef4a1d6fdb8987, 0x4743e8b3ab40082ed26786, 0x91c2ef4a1de8b336392f83, 0xdf0f35c26336397c24c782,
  0x333508ef4a1de863363997, 0x93a3ab4008ef4a6734c396, 0x21621de8b3ab40f3a3af93, 0x3bca35c2633639fcb55392,
  0x79602fd36635c2550f16dc, 0xb73d36392fd366b6a8bbdd, 0x97361de8b3ab402fd366d8, 0x85fc6336392fd3c760cdd9,
  0x10ab36392fd36608ef4acc, 0xb534ef4a1de8b3ae43f3cd, 0xba292fd36635c2bb440ac8, 0x3c756635c2633616fcb5c9,
  0xb6731de8b3ab40df8b859c, 0x7016c26336392f24c7609d, 0xd02436392fd366f7a15598, 0x0678c26336392f07f9b699,
  0xa137e8b3ab4008a3af428c, 0xfaefd36635c2631de8b38d, 0x812eab4008ef4a42f2a288, 0x822436392fd366f7a15589,
  0x8339e8b3ab4008d366359a, 0x7ea24a1de8b3ab37382e9b, 0x7f556635c263368c7c249e, 0x803508ef4a1de86336399f,
  0x9634ef4a1de8b3ae43f38a, 0x73cdd36635c2630f16fc8b, 0xbeae1de8b3ab40382ed28e, 0x56d5ab4008ef4a926fdb8f,
  0x9b38b3ab4008efaf42f2da, 0x9e7c6336392fd353f7a1db, 0x956708ef4a1de8a2ae43de, 0xd9602fd36635c2550f16df,
  0xf7621de8b3ab40f3a3afca, 0x02082fd36635c24a1de8cb, 0xb9a24a1de8b3ab37382ece, 0xa43bb3ab4008ef85926fcf,
  0xdeae1de8b3ab40382ed281, 0x6a2fb3ab4008ef6635c280, 0x32756635c2633616fcb585, 0x6dc34a1de8b3ab43f3a384,
  0xd8d3ab4008ef4a35c26391, 0x8a43e8b3ab40082ed26790, 0x84f3b3ab4008efd2673495, 0x72664008ef4a1dc2633694,
  0x2a7c6336392fd353f7a1c1, 0x149c35c26336391507f9c0, 0x9f361de8b3ab402fd366c5, 0x88f2ef4a1de8b3623738c4,
  0xf9d94a1de8b3ab7fdf8bd1, 0xdc0f35c26336397c24c7d0, 0x89a1d36635c263ca8c7cd5, 0x9a664008ef4a1dc26336d4,
  0xfb16c26336392f24c760f6, 0x7c4208ef4a1de8c36237f7, 0x2e0ac26336392f3d2d29f2, 0xc3b62fd36635c2d19c78f3,
  0x8f6fef4a1de8b373323be6, 0xb8b62fd36635c2d19c78e7, 0x6537e8b3ab4008a3af42e2, 0x48d16635c263360a1507e3,
  0x269208ef4a1de8d97332b6, 0xc84435c2633639263d2db7, 0x12d5ab4008ef4a926fdbb2, 0x4a2fb3ab4008ef6635c2b3,
  0xce38b3ab4008efaf42f2a6, 0xe79c35c26336391507f9a7, 0xd2156336392fd32d292ba2, 0x62a8d36635c2639c7826a3,
  0x0ced0101010101edb050ed, 0xe0b00101010101b0500cec, 0x1f3bb3ab4008ef85926fe9, 0xef39e8b3ab4008d36635e8,
  0x11a1d36635c263ca8c7cfd, 0x75f3b3ab4008efd26734fc, 0x78854008ef4a1d6bd973f9, 0x71bb6635c2633678263df8,
  0xa578c26336392f07f9b6ad, 0x8e2eab4008ef4a42f2a2ac, 0x760ac26336392f3d2d29a9, 0x3d6fef4a1de8b373323ba8,
  0xbd010101010101010101bd, 0xbc010101010101010101bc, 0x86d24008ef4a1df2a2aeb9, 0x57266336392fd3f9b6a8b8,
  0x0bd16635c263360a150731, 0x288cc26336392fb553f730, 0x2f1d35c2633639b3ab4035, 0xa378c26336392f07f9b634,
  0xda4208ef4a1de8c3623721, 0xd4634a1de8b3ab392fd320, 0xe41d35c2633639b3ab4025, 0x0f2eab4008ef4a42f2a224,
  0xa92d392fd36635a8bb4471, 0x27cdd36635c2630f16fc70, 0x53c34a1de8b3ab43f3a375, 0x0440392fd36635ef4a1d74,
  0x1bb36336392fd34008ef61, 0xfc6708ef4a1de8a2ae4360, 0xacf2ef4a1de8b362373865, 0xe632e8b3ab40088b859264,
  0x7a556635c263368c7c242a, 0x076bef4a1de8b3897fdf2b, 0xae2bd36635c263440a152e, 0x63082fd36635c24a1de82f,
  0xc5d3ab4008ef4a35c2633a, 0xdbf72fd36635c275ca8c3b, 0xe2af4008ef4a1d34c3623e, 0xead94a1de8b3ab7fdf8b3f,
  0x94634a1de8b3ab392fd36a, 0x8b16c26336392f24c7606b, 0xc437e8b3ab4008a3af426e, 0xd58cc26336392fb553f76f,
  0x9dc7392fd36635a1550f7a, 0xf8266336392fd3f9b6a87b, 0x90d24008ef4a1df2a2ae7e, 0x6bc7392fd36635a1550f7f,
  0xb10c01010101010cedb05d, 0x0db00101010101b0500c5c, 0xd6621de8b3ab40f3a3af59, 0xeb2bd36635c263440a1558,
  0xc640392fd36635ef4a1d4d, 0x0e756635c2633616fcb54c, 0xcf9208ef4a1de8d9733249, 0xadf9392fd366352bd19c48,
  0x08361de8b3ab402fd3661d, 0x4e32e8b3ab40088b85921c, 0xd78bab4008ef4a826bd919, 0xe3156336392fd32d292b18,
  0x5ded0101010101edb0500d, 0x500c01010101010cedb00c, 0x1e6bef4a1de8b3897fdf09, 0xb33508ef4a1de863363908,
  0x5b2d392fd36635a8bb4446, 0x2334ef4a1de8b3ae43f347, 0x384435c2633639263d2d42, 0x34f9392fd366352bd19c43,
  0x68891de8b3ab403bd59e56, 0x46bb6635c2633678263d57, 0x030f35c26336397c24c752, 0x8caf4008ef4a1d34c36253,
  0xdda8d36635c2639c782606, 0x9c8bab4008ef4a826bd907, 0x7db36336392fd34008ef02, 0xa0602fd36635c2550f1603,
  0xcd43e8b3ab40082ed26716, 0x1af72fd36635c275ca8c17, 0x41891de8b3ab403bd59e12, 0x1c854008ef4a1d6bd97313]

private def sboxPower (row : BitVec 88) (index : Nat) : UInt8 :=
  UInt8.ofBitVec (row.extractLsb' (8 * index) 8)

private def checkPowers (a : UInt8) (row : BitVec 88) : Bool :=
  let p := sboxPower row
  (squareByte a == p 0) && (mulByte (p 0) a == p 1) &&
  (squareByte (p 1) == p 2) && (squareByte (p 2) == p 3) &&
  (mulByte (p 3) (p 1) == p 4) && (squareByte (p 4) == p 5) &&
  (squareByte (p 5) == p 6) && (squareByte (p 6) == p 7) &&
  (squareByte (p 7) == p 8) && (mulByte (p 8) (p 3) == p 9) &&
  (mulByte (p 9) (p 0) == p 10) &&
  (affineByte (p 10) == EthLib.Cryptography.Aes.sbox a)

private theorem checkPowers_sound {a : UInt8} {row : BitVec 88} (h : checkPowers a row = true) :
    substituteByte a = EthLib.Cryptography.Aes.sbox a := by
  simp only [checkPowers, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [substituteByte, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem substituteByte_checked (high : Fin 16) :
    (List.range 16).all (fun lo =>
      let index := 16 * high.val + lo
      checkPowers index.toUInt8 (sboxPowers[index]?.getD 0)) := by
  fin_cases high <;> decide +kernel

set_option maxRecDepth 8192 in
theorem byte_substitute (byte : UInt8) :
    laneByte (substitute (bytePlanes byte)) = EthLib.Cryptography.Aes.sbox byte := by
  rw [laneByte_substitute, laneByte_bytePlanes]
  let high : Fin 16 := ⟨byte.toNat / 16, by have := byte.toNat_lt; omega⟩
  have member : byte.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have checked := List.all_eq_true.mp (substituteByte_checked high) _ member
  have index : 16 * high.val + byte.toNat % 16 = byte.toNat := by dsimp only [high]; omega
  exact checkPowers_sound (by simpa [index] using checked)

/-- The assembly circuit applies the FIPS 197 S-box independently to every byte lane. -/
theorem substitute_lane (a : Planes width) {lane : Nat} (inside : lane < width) :
    laneByte (atLane (substitute a) lane) =
      EthLib.Cryptography.Aes.sbox (laneByte (atLane a lane)) := by
  rw [atLane_substitute _ inside]
  simpa only [bytePlanes_laneByte] using byte_substitute (laneByte (atLane a lane))

end Crypto.AES128CTR
