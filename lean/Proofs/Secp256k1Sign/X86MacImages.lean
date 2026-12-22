import Proofs.Secp256k1Sign.X86MacKeep
import Proofs.Secp256k1Sign.X86StableCode
import Proofs.Secp256k1Sign.MacStable

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256
open Crypto.HMACSHA256.X86_64
open Crypto.Reference
open Crypto.Baseline (Authority Region)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

structure MacImages (fast : Bool) (os : KeyProfile.System) (base sp : BitVec 64) (s : Cpu) (authority : Authority) : Prop where
  shaAligned : (profileEntrySHA fast os base).toNat % 16 = 0
  entryTextValid : (entryImage base).Valid
  keyTextValid : (profileEntryKeyText fast os base).Valid
  finishTextValid : (profileEntryFinishText fast os base).Valid
  shaTextValid : (profileEntrySHAText fast os base).Valid
  codeCanonical : ∀ p, ProfileEntryImages fast os base p → canonical p = true
  shaRead : ∀ p, (profileEntrySHAText fast os base).Contains p → authority.readable p
  execute : ∀ p, ProfileEntryImages fast os base p → authority.executable p
  entryLoaded : entry.Loaded (routineAddress base entry) s.mem.read
  keyLoaded : (KeyProfile.x86Key os fast).Loaded (routineAddress base Crypto.HMACSHA256.X86_64.key) s.mem.read
  finishLoaded : (FinishProfile.x86Finish os fast).Loaded (routineAddress base Crypto.HMACSHA256.X86_64.finish) s.mem.read
  shaLoaded : finishSHALoaded fast (profileEntrySHA fast os base) s
  away : ∀ p, (work sp 920).Contains p → ¬ ProfileEntryImages fast os base p
  safe : ∀ p, ProfileEntryImages fast os base p → ¬ authority.writable p

private theorem mac_byte {sp addr len} {s t : Cpu}
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920)
    (apart : ClearRange sp 920 addr len) (i : Nat) (hi : i < len) :
    t.mem.read (addr + BitVec.ofNat 64 i) = s.mem.read (addr + BitVec.ofNat 64 i) :=
  same.read8 apart i hi

private theorem move_routine {sp addr} {s t : Cpu} (routine : Routine)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920)
    (apart : ClearRange sp 920 addr routine.image.size) (before : routine.Loaded addr s.mem.read) :
    routine.Loaded addr t.mem.read :=
  fun i hi => (mac_byte same apart i hi).trans (before i hi)

private theorem sha_move {fast base sp} {s t : Cpu}
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920)
    (clear : ClearRange sp 920 (finishSHAImage fast base).base (finishSHAImage fast base).bytes)
    (sha : finishSHALoaded fast base s) : finishSHALoaded fast base t := by
  cases fast
  · intro i hi
    exact (mac_byte same clear i hi).trans (sha i hi)
  · intro i hi
    exact (mac_byte same clear i hi).trans (sha i hi)

attribute [local irreducible] KeyProfile.x86Key FinishProfile.x86Finish

theorem MacImages.transfer {fast os base sp auth} {s t : Cpu} (h : MacImages fast os base sp s auth)
    (same : Stable (byteView s.mem) (byteView t.mem) sp 920) :
    MacImages fast os base sp t auth := by
  have clear {r : Region} (fit : r.Valid) (hit : ∀ p, r.Contains p → ProfileEntryImages fast os base p) :
      ClearRange sp 920 r.base r.bytes :=
    ClearRange.region fit (fun p x => h.away _ x.1 (hit _ x.2))
  have one := clear h.entryTextValid (fun _ hp => .inl hp)
  have two := clear h.keyTextValid (fun _ hp => .inr (.inl hp))
  have three := clear h.finishTextValid (fun _ hp => .inr (.inr (.inl hp)))
  have four := clear h.shaTextValid (fun _ hp => .inr (.inr (.inr hp)))
  simp only [profileEntryKeyText,profileKeyText] at two
  simp only [profileEntryFinishText,profileFinishText] at three
  simp only [profileEntrySHAText] at four
  have e := move_routine (addr := routineAddress base entry) entry same one h.entryLoaded
  have k := move_routine (addr := routineAddress base Crypto.HMACSHA256.X86_64.key)
    (KeyProfile.x86Key os fast) same two h.keyLoaded
  have f := move_routine (addr := routineAddress base Crypto.HMACSHA256.X86_64.finish)
    (FinishProfile.x86Finish os fast) same three h.finishLoaded
  have a := sha_move (fast := fast) (base := profileEntrySHA fast os base) same four h.shaLoaded
  exact ⟨h.shaAligned,h.entryTextValid,h.keyTextValid,h.finishTextValid,h.shaTextValid,
    h.codeCanonical,h.shaRead,h.execute,e,k,f,a,h.away,h.safe⟩

end Crypto.Secp256k1.Sign.X86_64
