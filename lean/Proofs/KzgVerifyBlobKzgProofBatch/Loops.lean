set_option autoImplicit false
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

inductive Loop where
  | validate | transcript | powers | products | differences
  deriving DecidableEq

structure Site where
  index : Nat
  offset : Nat
  backIndex : Nat
  backOffset : Nat
  stop : Nat

def Site.exitDelta (s : Site) := BitVec.ofNat 64 (s.stop - s.offset)
def Site.backDelta (s : Site) := BitVec.ofNat 64 s.offset - BitVec.ofNat 64 s.backOffset

def armSite : Loop → Site
  | .validate => ⟨54,216,93,372,380⟩
  | .transcript => ⟨111,444,138,552,560⟩
  | .powers => ⟨156,624,162,648,656⟩
  | .products => ⟨182,728,191,764,772⟩
  | .differences => ⟨213,852,257,1028,1036⟩

def rvSite : Loop → Site
  | .validate => ⟨56,166,103,328,332⟩
  | .transcript => ⟨143,470,177,572,578⟩
  | .powers => ⟨202,644,211,674,680⟩
  | .products => ⟨235,736,243,760,764⟩
  | .differences => ⟨269,832,310,968,972⟩

def x86Site : Loop → Site
  | .validate => ⟨51,206,99,427,438⟩
  | .transcript => ⟨120,537,148,661,672⟩
  | .powers => ⟨170,763,179,801,809⟩
  | .products => ⟨198,885,209,928,936⟩
  | .differences => ⟨228,1012,316,1379,1390⟩

theorem increment (i n : BitVec 64) (more : i.toNat < n.toNat) :
    (i + 1).toNat = i.toNat + 1 ∧ n.toNat - (i + 1).toNat + 1 = n.toNat - i.toNat := by
  have bound := n.isLt
  have eq : (i + 1).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  rw [eq]
  omega

#print axioms increment
end Crypto.Kzg.VerifyBlobKzgProofBatch
