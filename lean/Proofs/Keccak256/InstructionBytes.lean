import Proofs.Keccak256.Code

namespace Crypto.Keccak256

def byteLength (chunks : List (Array UInt8)) : Nat :=
  (chunks.flatMap Array.toList).length

/-- A decoder result records the precise byte interval of its instruction.
This lets a later execution proof use the same decoder on the fetched bytes. -/
structure DecodedBytes {Instr : Type} (decode : Array UInt8 → Option Instr) (width : Instr → Nat)
    (chunks : List (Array UInt8)) (start pos : Nat) (instr : Instr) where
  before : List (Array UInt8)
  bytes : Array UInt8
  after : List (Array UInt8)
  partition : chunks = before ++ bytes :: after
  address : pos = start + byteLength before
  decoded : decode bytes = some instr
  size : bytes.size = width instr

theorem decodedBytes {Instr : Type} {decode : Array UInt8 → Option Instr} {width : Instr → Nat}
    {limit : Nat} {chunks : List (Array UInt8)} {start pos : Nat} {instr : Instr}
    {sites : List (Nat × Instr)}
    (decoded : decodeSequence decode width limit start chunks = some sites)
    (present : (pos, instr) ∈ sites) :
    Nonempty (DecodedBytes decode width chunks start pos instr) := by
  induction chunks generalizing start sites with
  | nil =>
    by_cases endReached : start = limit
    · simp [decodeSequence, endReached] at decoded
      subst sites
      simp at present
    · simp [decodeSequence, endReached] at decoded
  | cons head tail ih =>
    cases headDecoded : decode head with
    | none => simp [decodeSequence, headDecoded] at decoded
    | some current =>
      by_cases sized : 0 < width current ∧ width current = head.size
      · have progress : 0 < head.size := sized.2 ▸ sized.1
        cases tailDecoded : decodeSequence decode width limit (start + head.size) tail with
        | none => simp [decodeSequence, headDecoded, sized.2, progress, tailDecoded] at decoded
        | some later =>
          have list : (start, current) :: later = sites := by
            simpa [decodeSequence, headDecoded, sized.2, progress, tailDecoded, guard] using decoded
          subst sites
          rcases List.mem_cons.mp present with entry | rest
          · have same := Prod.mk.inj entry
            obtain ⟨rfl, rfl⟩ := same
            exact ⟨⟨[], head, tail, rfl, by simp [byteLength], headDecoded, sized.2.symm⟩⟩
          · obtain ⟨result⟩ := ih tailDecoded rest
            refine ⟨⟨head :: result.before, result.bytes, result.after, ?_, ?_, result.decoded, result.size⟩⟩
            · simp only [List.cons_append, List.cons.injEq, true_and]
              exact result.partition
            · calc
                pos = start + head.size + byteLength result.before := result.address
                _ = start + byteLength (head :: result.before) := by simp [byteLength, Nat.add_assoc]
      · simp [decodeSequence, headDecoded, sized, guard] at decoded
        change (none : Option (List (Nat × Instr))) = some sites at decoded
        cases decoded

theorem DecodedBytes.extract {Instr : Type} {decode : Array UInt8 → Option Instr} {width : Instr → Nat}
    {chunks : List (Array UInt8)} {start pos : Nat} {instr : Instr}
    (site : DecodedBytes decode width chunks start pos instr) :
    ((chunks.flatMap Array.toList).drop (pos - start)).take (width instr) = site.bytes.toList := by
  have offset : pos - start = byteLength site.before := by have := site.address; omega
  have split := congrArg (fun chunks =>
    ((chunks.flatMap Array.toList).drop (byteLength site.before)).take (width instr)) site.partition
  rw [offset]
  exact split.trans (by simp [byteLength, ← site.size])

abbrev CodeAddress := BitVec 64

/-- The loader binds the byte memory to the independently checked code
image. Each step can therefore obtain its instruction from memory. -/
def CodeLoaded (read : CodeAddress → UInt8) (base : CodeAddress) (chunks : List (Array UInt8)) : Prop :=
  ∀ offset < byteLength chunks,
    read (base + BitVec.ofNat 64 offset) = (chunks.flatMap Array.toList)[offset]!

def fetchBytes (read : CodeAddress → UInt8) (pc : CodeAddress) (count : Nat) : Array UInt8 :=
  ((List.range count).map fun i => read (pc + BitVec.ofNat 64 i)).toArray

theorem DecodedBytes.fetch_code {Instr : Type} {decode : Array UInt8 → Option Instr} {width : Instr → Nat}
    {chunks : List (Array UInt8)} {pos : Nat} {instr : Instr}
    (site : DecodedBytes decode width chunks 0 pos instr) {read : CodeAddress → UInt8} {base : CodeAddress}
    (loaded : CodeLoaded read base chunks) :
    decode (fetchBytes read (base + BitVec.ofNat 64 pos) (width instr)) = some instr := by
  have bytes : fetchBytes read (base + BitVec.ofNat 64 pos) (width instr) = site.bytes := by
    apply Array.toList_inj.mp
    simp only [fetchBytes, List.toList_toArray]
    apply List.ext_getElem
    · simpa using site.size.symm
    intro j source target
    have inside : j < width instr := by simpa using source
    have address : base + BitVec.ofNat 64 pos + BitVec.ofNat 64 j =
        base + BitVec.ofNat 64 (pos + j) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
    have posBefore : pos = byteLength site.before := by simpa using site.address
    have imageLength : byteLength chunks = pos + site.bytes.size + byteLength site.after := by
      have size := congrArg byteLength site.partition
      simpa [byteLength, posBefore, Nat.add_assoc] using size
    have access := loaded (pos + j) (by rw [imageLength, site.size]; omega)
    rw [List.getElem_map, List.getElem_range, address, access]
    have sliced := congrArg (fun data : List UInt8 => data[j]!) site.extract
    simp only [Nat.sub_zero] at sliced
    have inImage : pos + j < (chunks.flatMap Array.toList).length := by
      change pos + j < byteLength chunks
      rw [imageLength, site.size]
      omega
    have inSlice : j < ((chunks.flatMap Array.toList).drop pos).length := by
      rw [List.length_drop]
      change j < byteLength chunks - pos
      rw [imageLength, site.size]
      omega
    have inTake : j < (((chunks.flatMap Array.toList).drop pos).take (width instr)).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨inside, inSlice⟩
    change (((chunks.flatMap Array.toList).drop pos).take (width instr))[j]! = site.bytes.toList[j]! at sliced
    rw [getElem!_pos (((chunks.flatMap Array.toList).drop pos).take (width instr)) j inTake,
      getElem!_pos site.bytes.toList j target, List.getElem_take, List.getElem_drop] at sliced
    rw [getElem!_pos (chunks.flatMap Array.toList) (pos + j) inImage]
    simpa [Nat.add_comm] using sliced
  rw [bytes, site.decoded]

end Crypto.Keccak256
