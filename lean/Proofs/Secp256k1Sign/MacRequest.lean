import Proofs.Secp256k1Sign.MacLink

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)

set_option maxHeartbeats 1500000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac

/-- The separator register has no significance for the initial, statically
    zeroed seed, or when hashing just V. -/
def separator (kind : HeaderKind) (reg : BitVec 64) := if kind = .update then reg else 0#64

def request (kind : HeaderKind) (reg : BitVec 64) (k v tail : ByteArray) : Mac :=
  ⟨k,macMessage kind v tail (separator kind reg)⟩

structure RequestReady (kind : HeaderKind) (m : Memory) (sp reg len : BitVec 64)
    (k v tail : ByteArray) : Prop where
  state : MacState m sp k v tail
  first : kind = .initial → m.read8 (sp + 120#64) = 0#8
  seed : kind = .initial → tail.size = 64
  size : kind = .update → len = BitVec.ofNat 64 (33 + tail.size)

variable {kind : HeaderKind} {m n : Memory} {sp reg len : BitVec 64} {k v tail : ByteArray}

theorem prepare_separator (kind : HeaderKind) (m : Memory) (sp reg len : BitVec 64) :
    prepareMac kind m sp (separator kind reg) len = prepareMac kind m sp reg len := by
  cases kind <;> rfl

theorem RequestReady.frame (h : RequestReady kind m sp reg len k v tail) :
    let c := request kind reg k v tail
    MacFrame (prepareMac kind m sp reg len) sp c ∧ c.Valid ∧ c.k.size = 32 ∧ c.m.size ≤ 97 := by
  have hv := h.state.valueSize
  have ht := h.state.tailSize
  have first : kind = .initial → m.read8 (sp + 120#64) = (separator kind reg).setWidth 8 := by
    intro eq
    rw [h.first eq,eq]
    rfl
  have size : kind.lengthWord len = BitVec.ofNat 64
      (macMessage kind v tail (separator kind reg)).size := by
    cases kind
    · simp [HeaderKind.lengthWord,macMessage,hv,h.seed rfl]
    · simp [HeaderKind.lengthWord,macMessage,hv,h.size rfl]
    · simp [HeaderKind.lengthWord,macMessage,hv]
  have enc := h.state.ready kind (separator kind reg) len first size
  rw [prepare_separator] at enc
  refine ⟨enc.1,enc.2,h.state.keySize,?_⟩
  simp only [request,macMessage]
  split
  · omega
  · simp [hv]
    omega

theorem RequestReady.updated (h : RequestReady kind m sp reg len k v tail)
    (hi : sp.toNat + 424 ≤ 2^64) (key : Bool)
    (out : MacOutput (prepareMac kind m sp reg len) n sp (request kind reg k v tail)) :
    let c := request kind reg k v tail
    MacState (copyTag n sp key) sp (if key then c.tag else k) (if key then v else c.tag) tail := by
  rw [← prepare_separator kind m sp reg len] at out
  exact MacOutput.finish (kind := kind) (sep := separator kind reg) (len := len) key h.state hi out

theorem RequestReady.public {m' sp' reg' len' k' v' tail'}
    (h : RequestReady kind m sp reg len k v tail)
    (g : RequestReady kind m' sp' reg' len' k' v' tail') (sz : tail.size = tail'.size) :
    shape (request kind reg k v tail) = shape (request kind reg' k' v' tail') := by
  cases kind <;> simp [shape,request,macMessage,h.state.keySize,g.state.keySize,
    h.state.valueSize,g.state.valueSize,sz]

end Crypto.Secp256k1.Sign
