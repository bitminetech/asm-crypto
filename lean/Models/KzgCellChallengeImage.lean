import Models.KzgCellChallengeProfiles

namespace Crypto.Kzg.CellChallenge

/-- Addresses in the transcript body are relative to entry + 64. -/
structure LinkedImage where
  code : ByteArray
  shaOffset : Int
  digestOffset : Int

def Profiles.Linked.body (p : Profiles.Linked) : LinkedImage where
  code := ⟨p.bodyBytes⟩
  shaOffset := p.shaDelta - 64
  digestOffset := p.digestDelta - 64

theorem Profiles.Linked.body_code (p : Profiles.Linked) :
    p.body.code.data = p.instructions.extract 64 p.instructions.size := p.bodyExact

end Crypto.Kzg.CellChallenge
