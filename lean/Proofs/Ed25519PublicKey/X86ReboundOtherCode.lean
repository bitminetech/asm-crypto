import Proofs.Ed25519PublicKey.X86ReboundSHAReplay

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength decodeSequence decodedBytes fetchBytes instructionAt)
open Crypto.SHA512Block.X86_64 (seedDecode wrapperImage wrapperInitImage updateImage finalImage blockImage decodeChunk)

private theorem instructionStart_lt {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {off : Nat} {found : Instr}
    (decoded : instructionAt (decodeSequence decoder Instr.len (byteLength image) 0 image) off = some found)
    (positive : 0 < found.len) : off < byteLength image := by
  unfold instructionAt at decoded
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, found) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨⟨before, bytes, after, partition, address, _, size⟩⟩ := decodedBytes scanned present
  rw [partition]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at *
  omega

private theorem decodeStart_positive {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {off : Nat} {found : Instr}
    (decoded : instructionAt (decodeSequence decoder Instr.len (byteLength image) 0 image) off = some found)
    (nonempty : ∀ part ∈ image, 0 < part.size) : 0 < found.len := by
  unfold instructionAt at decoded
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, found) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨⟨before, bytes, after, partition, _, _, size⟩⟩ := decodedBytes scanned present
  rw [← size]
  exact nonempty _ (by rw [partition]; simp)

private theorem scalarFetchStart {decoder : Array UInt8 → Option Instr} {code : List (Array UInt8)}
    {base : Val} {s : Cpu} {result : Instr}
    (body : ∀ bytes ∈ code, 0 < bytes.size)
    (fetched : Crypto.X86_64.FieldReplay.fetch decoder code base s = some result) :
    (s.rip - base).toNat < byteLength code := by
  let off := (s.rip - base).toNat
  change (instructionAt (decodeSequence decoder Instr.len (byteLength code) 0 code) off).bind
    (fun i => decoder (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip i.len)) = _ at fetched
  obtain ⟨found, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
  exact instructionStart_lt parsed (decodeStart_positive parsed body)

private theorem mulFetchStart {code : List (Array UInt8)} {base : Val} {s : Cpu} {result : Instr}
    (body : ∀ bytes ∈ code, 0 < bytes.size) (fetched : Crypto.Poly1305.X86_64.fetch code base s = some result) :
    (s.rip - base).toNat < byteLength code := by
  let off := (s.rip - base).toNat
  let decoder := Crypto.Poly1305.X86_64.decodeChunk
  change (instructionAt (decodeSequence decoder Instr.len (byteLength code) 0 code) off).bind
    (fun i => decoder (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip i.len)) = _ at fetched
  obtain ⟨found, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
  exact instructionStart_lt parsed (decodeStart_positive parsed body)

def nonSHAAuthority (windows : Bool) (base : Val) (auth : Authority) : Authority :=
  {auth with executable := fun p => auth.executable p ∧
    2624 ≤ (p - imageBase windows base .sha512).toNat}

private theorem derivedSHAOffset (windows : Bool) (base : Val) :
    imageBase windows base .shaInit = imageBase windows base .sha512 + 80#64 ∧
    imageBase windows base .shaUpdate = imageBase windows base .sha512 + 176#64 ∧
    imageBase windows base .shaFinal = imageBase windows base .sha512 + 496#64 ∧
    imageBase windows base .shaBlocks = imageBase windows base .sha512 + 784#64 := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, BitVec.add_assoc] <;> rfl

private theorem fetchIsInside {s base other : Val} {delta count : Nat}
    (rel : other = base + BitVec.ofNat 64 delta) (bound : (s - other).toNat < count)
    (fits : delta + count ≤ 2624) : (s - base).toNat < 2624 := by
  have recovered : s = other + BitVec.ofNat 64 (s - other).toNat := (address_reconstruct other s).symm
  have hm : (other + BitVec.ofNat 64 (s - other).toNat - base) =
      BitVec.ofNat 64 (delta + (s - other).toNat) := by
    rw [rel, BitVec.ofNat_add, BitVec.add_assoc, Crypto.ARM64.Imported.address_delta]
  rw [(congrArg (fun p : Val => p - base) recovered).trans hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem shaLinkedStart {windows base s i} (r : LinkedRoutine)
    (found : Crypto.Ed25519.PublicKey.X86_64.routineFetch windows base r s = some i)
    (outside : 2624 ≤ (s.rip - imageBase windows base .sha512).toNat) :
    routineFetch windows base r s = some i := by
  cases r
  case sha512 =>
    exact (Nat.not_lt_of_ge outside (Nat.lt_of_lt_of_le
      (scalarFetchStart (by decide +kernel : ∀ part ∈ wrapperImage, 0 < part.size) found)
      (by decide +kernel))).elim
  case shaInit =>
    exact (Nat.not_lt_of_ge outside (fetchIsInside (derivedSHAOffset windows base).1
      (mulFetchStart (by decide +kernel : ∀ part ∈ wrapperInitImage, 0 < part.size) found)
      (by decide +kernel))).elim
  case shaUpdate =>
    exact (Nat.not_lt_of_ge outside (fetchIsInside (derivedSHAOffset windows base).2.1
      (scalarFetchStart (by decide +kernel : ∀ part ∈ updateImage, 0 < part.size) found)
      (by decide +kernel))).elim
  case shaFinal =>
    exact (Nat.not_lt_of_ge outside (fetchIsInside (derivedSHAOffset windows base).2.2.1
      (scalarFetchStart (by decide +kernel : ∀ part ∈ finalImage, 0 < part.size) found)
      (by decide +kernel))).elim
  case shaBlocks =>
    exact (Nat.not_lt_of_ge outside (fetchIsInside (derivedSHAOffset windows base).2.2.2
      (scalarFetchStart (by decide +kernel : ∀ part ∈ blockImage, 0 < part.size) found)
      (by decide +kernel))).elim
  all_goals exact found

theorem Replay.fromNonSHA {windows base auth s out events}
    (path : LinkedReplay windows base (nonSHAAuthority windows base auth) s events out)
    (positive : ∀ e ∈ events, 0 < e.2.1.len) :
    Replay windows base auth s events out := by
  induction path with
  | nil => exact .nil _
  | @step s out i data events r fetched form granted rest ih =>
    have inside : Crypto.X86_64.DataByte ⟨false, s.rip, i.len⟩ s.rip :=
      ⟨0, positive _ List.mem_cons_self, by simp⟩
    have atPC := (granted.1 s.rip inside).2
    exact .step r (shaLinkedStart r fetched atPC.2) form
      ⟨fun p fit => ⟨(granted.1 p fit).1, (granted.1 p fit).2.1⟩, granted.2⟩
      (ih (fun e present => positive e (List.mem_cons_of_mem _ present)))

end Crypto.Ed25519.PublicKey.X86_64.Rebound
