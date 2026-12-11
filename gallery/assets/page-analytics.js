(() => {
  const { location, navigator } = window;
  if (location.hostname !== "notebooks.gimlelabs.com" || navigator.doNotTrack === "1") return;

  const referrer = document.referrer ? new URL(document.referrer) : null;
  const campaignParameters = {
    utm_source: "campaign_source",
    utm_medium: "campaign_medium",
    utm_campaign: "campaign_name",
    utm_content: "campaign_content",
  };
  const query = new URLSearchParams(location.search);
  const campaign = {};
  for (const [parameter, field] of Object.entries(campaignParameters)) {
    const value = query.get(parameter)?.trim();
    if (value) campaign[field] = value;
  }

  const measurementId = "G-BY6TPTMSPL";
  window.dataLayer = window.dataLayer || [];
  window.gtag = function () {
    window.dataLayer.push(arguments);
  };
  window.gtag("js", new Date());
  window.gtag("config", measurementId, {
    allow_google_signals: false,
    allow_ad_personalization_signals: false,
    page_location: location.origin + location.pathname,
    page_referrer: referrer && /^https?:$/.test(referrer.protocol) ? referrer.origin + "/" : "",
    ...campaign,
    content_group: "Glitnir / notebook gallery",
    site_area: "notebook_gallery",
  });

  const tag = document.createElement("script");
  tag.async = true;
  tag.src = "https://www.googletagmanager.com/gtag/js?id=" + measurementId;
  document.head.appendChild(tag);
})();
