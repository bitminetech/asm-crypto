import Proofs.BlsSign.RISCVParser
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (key secretOut)
open Crypto.BlsSkToPk (accepted_iff)

open Crypto.BlsSecretKey.RISCV64 (entryImage modulusAddress Path validKey public_trace)
open Crypto.Poly1305.RISCV64 (loaded LeafGrants)

def parserBase (base : Address) := base + BitVec.ofInt 64 CallSite.secret.delta

structure Installed (base : Address) (s : CPU) : Prop where
  access : ParserAccess s
  image : loaded BlsSecretKey.RISCV64.instructions (parserBase base) s
  entry : LeafGrants entryImage (parserBase base) s
  constants : s.mem.canRead (modulusAddress s) 32 = true
  aligned : (modulusAddress s).toNat % 8 = 0

def Native (base : Address) (s : CPU) (e : List (List Access)) (t : CPU) : Prop :=
  Crypto.Poly1305.RISCV64.Replay BlsSecretKey.RISCV64.instructions (parserBase base) s
    (BlsSecretKey.RISCV64.path (accepted (key s))) e t

theorem Installed.pair (p : Launched l msg base a s) (q : Launched l msg base b t)
    (v : Space l (a.reg 2) 3232) (w : Space l (b.reg 2) 3232)
    (r : Installed base s) (u : Installed base t)
    (stack : a.reg 2 = b.reg 2) (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ e, Native base s e (secretOut s) ∧ Native base t e (secretOut t) := by
  have eq : accepted (key s) = accepted (key t) := by rw [p.key v,q.key w,ok]
  have x : accepted (key s) = true ↔ validKey s := accepted_iff _
  have y : accepted (key t) = true ↔ validKey t := accepted_iff _
  obtain ⟨e,f,g,i⟩ := BlsSecretKey.RISCV64.replay s (base := parserBase base) p.pc r.image
    r.entry r.constants r.aligned r.access.literal _ x
  obtain ⟨j,k,m,n⟩ := BlsSecretKey.RISCV64.replay t (base := parserBase base) q.pc u.image
    u.entry u.constants u.aligned u.access.literal _ y
  have left := i.full
  rw [eq] at i x
  have same : BlsSecretKey.RISCV64.SamePublic s t :=
    ⟨p.pc.trans q.pc.symm,p.stack.trans (by rw [stack];exact q.stack.symm),
      p.link.trans q.link.symm,p.ptr.trans q.ptr.symm,p.scalar.trans (by rw [stack];exact q.scalar.symm),
      x.symm.trans y⟩
  have events := public_trace same _ r.access.literal u.access.literal x y i n
  rw [events] at left
  exact ⟨_,left,n.full⟩

theorem Native.length {e : List (List Access)} (h : Native base s e t) : e.length ≤ 123 := by
  unfold Native at h
  rw [h.event_count]
  cases accepted (key s) <;> decide +kernel

#print axioms Installed.pair
#print axioms Native.length

end Crypto.BlsSign.RISCV64.Stages
